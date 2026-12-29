import Dogma.UsualActs

set_option autoImplicit false
namespace Dogma.Usual.Shared.Tests
open Origin


def evt (k : Key) : Case :=
  ⟨⟨k,10,k,.statute,6,7,.doAct,.money 1,1⟩,⟨true,.event,.code⟩,none,[],none⟩
def gainRow (k c : Nat) (a : Option Bool) : Case :=
  ⟨⟨k,11,90,.enrichment,6,c,.doAct,.money 1,2⟩,⟨true,.unsupportedGain,.none⟩,none,[],a⟩
def knownGain := gainRow 91 7 (some true)
def openGain := gainRow 92 8 none
def earned : Bond := ⟨101,12,101,.unilateral,1,2,.doAct,.money 1,23⟩
def unilateral (a : Person) (z : Bond) (ps : List Specific.Power := []) : Case :=
  ⟨z,⟨true,.unilateral,.none⟩,some a,ps,none⟩
def stranger : Bond := ⟨131,12,130,.unilateral,5,2,.doAct,.money 1,7⟩
def permit (s : Specific.Source) : Specific.Power := ⟨s,⟨4,none,.create stranger⟩⟩
def externalRow := unilateral 4 stranger [permit .contract]
def oneAct : Item (Person × List (Key × Person × Nat)) :=
  ⟨120,12,⟨5,1⟩,(1,[(121,2,9),(122,3,13)])⟩
def effects (i : Item (Person × List (Key × Person × Nat))) : List Case :=
  i.what.2.map fun (key,c,n) => unilateral i.what.1
    ⟨key,i.deal,i.uid,.unilateral,i.what.1,c,.doAct,.money 1,n⟩
def multi := effects oneAct ++ [externalRow,evt 81,evt 82]
def related := [unilateral 1 earned,knownGain,openGain,evt 81,evt 82]

def denied := [unilateral 1 earned,knownGain,gainRow 92 8 (some false),evt 81,evt 82]
def openCase := [unilateral 1 earned,gainRow 91 7 none,openGain,evt 81,evt 82]
def splitKey := {stranger with key:=132,debtor:=4,creditor:=6}
def bothKinds := [externalRow,unilateral 4 splitKey]
def other := unilateral 8 {splitKey with debtor:=8}

theorem evidence (v : Reading) :
    study v related=some ⟨5,some .unknown,1,some .yes⟩ ∧
    Shared.read v identity bySource related=some ⟨5,some .unknown,1,1,some true,some true,some true⟩ ∧
    Shared.read v bySource bySource related=some ⟨5,some .yes,1,1,some true,some true,some true⟩ ∧
    Shared.read v bySource bySource denied=none ∧
    Shared.read v bySource bySource openCase=some ⟨5,some .unknown,1,1,some true,some true,some true⟩ ∧
    Shared.read v bySource bySource []=some ⟨0,none,0,0,none,none,none⟩ := by
  cases v <;> decide

theorem unitOfCount (v : Reading) :
    Shared.read v bySource bySource multi=
      some ⟨5,some .yes,3,2,some true,some false,some false⟩ ∧
    Shared.read v bySource identity multi=
      some ⟨5,some .yes,3,3,some true,some true,some true⟩ ∧
    Shared.read v bySource bySource bothKinds=
      some ⟨2,some .yes,2,1,some false,some true,some false⟩ ∧
    Shared.read v bySource bySource [externalRow,other]=none ∧
    Shared.read v bySource bySource [externalRow,externalRow]=none := by
  cases v <;> decide

theorem impossible (v : Reading) :
    ¬∃ r, Shared.read v bySource bySource related=some r ∧ endorses r.action false := by
  rw [(evidence v).2.2.1]
  rintro ⟨_,eq,q,h,a⟩
  cases eq; cases h; cases a

end Dogma.Usual.Shared.Tests
