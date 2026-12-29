import Dogma.NoCoercionPayment
import Dogma.VoluntaryBonusTests

set_option autoImplicit false
namespace Dogma.Conditions.NoCoercion.Tests
open Music VoluntaryBonus



def premium : Bond := ⟨31,90,72,.agreement,1,2,.doAct,.money 6,30⟩
def fixedFee : Bond := {premium with key := 32, units := 100}
def likeIt : Item Approval := ⟨12,90,⟨2,2⟩,⟨1,2,78⟩⟩
def feeReceipt : Item Delivery := ⟨13,90,⟨2,3⟩,⟨32,1,2,.money 6,100⟩⟩
def remit (n : Nat) : Item Delivery := ⟨14,90,⟨3,1⟩,⟨31,1,2,.money 6,n⟩⟩
def showFile : Engagement :=
  ⟨⟨11,90,⟨2,1⟩,78⟩,premium,fixedFee,[likeIt],[feeReceipt],[14]⟩
def fine : Clause := ⟨51,.penalty,.breach⟩
def loss : Clause := ⟨52,.other 901,.breach⟩
def automatic : Clause := {loss with trigger := .refusal}
def offer : File :=
  ⟨showFile,⟨4,0⟩,.yes,true,[true,false],.instruction,some [52,51],[fine,loss]⟩
def jury := {offer with pass := [true]}
def attached := {offer with clauses := [fine,automatic]}
def binding := {offer with step := .approval}
def paidFile (p : Item Delivery) :=
  {offer with music := {showFile with payments := [feeReceipt,p]}}
def completePay := paidFile (remit 30)
def back : Bond := ⟨14,90,14,.enrichment,2,1,.doAct,.money 6,30⟩


def roll : Docket := ⟨[],some [.term loss,.principal premium,.term fine]⟩

def appendRule (r : Rider) : Docket :=
  ⟨[r],some [.term loss,.principal premium,.extra r,.term fine]⟩

def charge (a z : Nat) : Rider := ⟨91,premium,some false,.expense a z⟩
def costs (a z : Nat) := appendRule (charge a z)

theorem original :
    (balance fixedFee offer.cut showFile.payments).openAmount = 0 ∧
    rest offer = 30 ∧ power offer = some (.absolute 1) ∧
    free offer roll = some true ∧ effects offer roll true = some [] ∧
    effects offer roll false = some [] ∧ unrestricted offer roll = .unknown ∧
    query offer roll true (.extra (charge 0 1)) = none ∧
    query offer roll true (.term loss) = some false ∧
    query offer roll true (.principal premium) = some false ∧
    query offer roll true (.principal fixedFee) = none ∧
    voluntary offer (remit 30) = false ∧
    disposition offer (remit 30) .unknown = none ∧
    alternative completePay (remit 30) back roll = some true := by decide



def fineOnRefusal := {fine with trigger := Trigger.refusal}
def changed := {offer with clauses := [fineOnRefusal,loss]}
def updated := {roll with filed := some [.term loss,.principal premium,.term fineOnRefusal]}
theorem change51 :
    inventory changed = true ∧ power changed = power offer ∧
    evaluate changed = some ⟨.absolute 1,30,0,[fineOnRefusal]⟩ ∧
    free changed roll = none ∧ free changed updated = some false ∧
    select changed updated true .bonus = some [] ∧
    select changed updated true .otherClaim = some [.term fineOnRefusal] ∧
    select changed updated true .consequence = some [] ∧
    free attached {roll with filed := some [.term automatic,.principal premium,.term fine]} =
      some false := by decide



def trimmed := {attached with clauses := [fine],register := some [51]}
def oldRoll : Docket := ⟨[],some [.term automatic,.principal premium,.term fine]⟩
theorem omissions :
    recognize trimmed = some true ∧ free trimmed oldRoll = none ∧
    free offer {roll with filed := none} = none ∧
    free offer {roll with filed := some [.principal premium,.term fine]} = none ∧
    free offer {roll with filed := some [.term fine,.term loss]} = none ∧
    free offer {roll with filed := some [.principal premium,.term fine,.term fine,.term loss]} = none ∧
    free offer {roll with sources := [charge 0 0]} = none ∧
    free offer {roll with sources := [charge 0 1]} = none ∧
    free offer {costs 0 1 with sources := [charge 0 1,charge 0 1]} = none ∧
    free offer {costs 0 1 with sources := [charge 0 0]} = none ∧
    free {offer with facts := .unknown} roll = none ∧
    free {offer with register := none} roll = none ∧
    free {offer with music := {showFile with approvals := []}} roll = none ∧
    free {offer with music := {showFile with approvals :=
      [{likeIt with what := {likeIt.what with patron := 2}}]}} roll = none := by decide

theorem bindingOrMixed :
    power binding = power offer ∧ rest binding = 30 ∧
    collectible (reading binding.step) binding.music binding.cut = some 30 ∧
    select binding roll true .bonus = some [.principal premium] ∧
    select binding roll true .otherClaim = some [.term fine] ∧
    select binding roll true .unspecified = some [.term loss] ∧
    free binding roll = some false ∧ power jury = some (.mixed 1) ∧
    effects jury roll true = some [] ∧ effects jury roll false = some [] ∧
    free jury roll = some false ∧ free {jury with outside := false} roll = none := by decide



theorem oneUnit :
    free offer (costs 0 0) = some true ∧ free offer (costs 1 1) = some true ∧
    free offer (costs 0 1) = some false ∧
    effects offer (costs 0 1) offer.outside = some [] ∧
    select offer (costs 0 1) false .bonus = some [] ∧
    select offer (costs 0 1) false .otherClaim = some [] ∧
    select offer (costs 0 1) false .consequence = some [.extra (charge 0 1)] ∧
    free offer (appendRule {charge 0 1 with target := fixedFee}) = some true ∧
    recovery completePay (remit 30) back = some none ∧
    alternative completePay (remit 30) back (costs 0 1) = some false ∧
    free offer (appendRule ⟨94,premium,none,.lapse 35⟩) = some false := by decide

def separateSuit : Rider := ⟨92,premium,none,.claim 3 1⟩
theorem anotherClaim :
    select offer (appendRule separateSuit) true .otherClaim = some [.extra separateSuit] ∧
    select offer (appendRule separateSuit) true .bonus = some [] ∧
    free offer (appendRule separateSuit) = some false ∧
    free offer (appendRule {separateSuit with effect := .claim 1 1}) = some true ∧
    free offer (appendRule {separateSuit with effect := .claim 3 0}) = some true := by decide



def over := paidFile (remit 32)
def twoBack : Bond := ⟨14,90,14,.enrichment,2,1,.doAct,.money 6,2⟩
def unmarked := {completePay with music := {completePay.music with voluntary := []}}
def noApproval := {completePay with music := {completePay.music with approvals := []}}
theorem payment :
    voluntary completePay (remit 30) = true ∧
    disposition completePay (remit 30) .unknown = some (.keep 30) ∧
    recovery completePay (remit 30) {back with basis := .restitution} = none ∧
    disposition completePay feeReceipt .yes = none ∧
    voluntary noApproval (remit 30) = true ∧ disposition noApproval (remit 30) .yes = none ∧
    voluntary unmarked (remit 30) = false ∧ disposition unmarked (remit 30) .yes = none ∧
    disposition over (remit 32) .unknown = none ∧
    disposition over (remit 32) .conflict = none ∧
    disposition over (remit 32) .yes = some (.excess 30 twoBack) ∧
    recovery over (remit 32) (reverseClaim (remit 32)) = none ∧
    disposition (paidFile (remit 29)) (remit 29) .unknown = some (.keep 29) ∧
    alternative (paidFile (remit 29)) (remit 29) (reverseClaim (remit 29)) roll = none := by
  decide

def later := {remit 3 with uid := 15,time := ⟨3,2⟩}
def installments (n : Nat) := {offer with music := {showFile with
  payments := [feeReceipt,remit n,later], voluntary := [14,15]}}
theorem successive :
    disposition (installments 29) (remit 29) .unknown = some (.keep 29) ∧
    disposition (installments 29) later .yes =
      some (.excess 1 {twoBack with key := 15,source := 15}) ∧
    disposition (installments 32) later .yes =
      some (.excess 0 {twoBack with key := 15,source := 15,units := 3}) ∧
    disposition {installments 29 with cut := ⟨3,1⟩} later .yes = none := by decide



theorem today_insufficient :
    ¬∃ predict : File → Option (List Route) → Option Bool,
      ∀ (g : File) (d : Docket), Valid g d →
        predict g (effects g d g.outside) = free g d := by
  rintro ⟨predict,all⟩
  have a := all offer (costs 0 0) ((validInput_iff ..).mp (by decide))
  have b := all offer (costs 0 1) ((validInput_iff ..).mp (by decide))
  have wrong : some true = (some false : Option Bool) := a.symm.trans b
  contradiction




theorem possible (n : Nat) (pos : 0 < n) :
    ∃ (g : File) (p : Item Delivery) (d : Docket),
      g.music.bonus.units = n ∧ p.what.units = n ∧
      alternative g p (reverseClaim p) d = some true ∧
      free (without g p) d = some true ∧ unrestricted (without g p) d = .unknown := by
  let g := VoluntaryBonus.Tests.given n
  let p := paid 7 n
  let f := without g p
  let d : Docket := ⟨[],some (enumerate f [])⟩
  have pair : paired g p (reverseClaim p) = true := VoluntaryBonus.Tests.possible n pos
  have v : Covered f d := by
    refine ⟨.nil,_,rfl,?_,enumerate_iff f []⟩
    apply (EventKeys.distinct_iff _).mp
    change EventKeys.distinct [0,43,45,47,49,51,53,55] = true
    decide
  have ok := (pair_iff g p _ d).mpr ⟨pair,v,by simp [d,NoExtra]⟩
  obtain ⟨h,c,_⟩ := (alternative_iff ..).mp ok
  exact ⟨g,p,d,rfl,rfl,ok,(free_iff ..).mpr ⟨⟨⟨_,h⟩,v⟩,c⟩,
    (alternatives ok).2.2.2.2.2.2.2.2⟩

end Dogma.Conditions.NoCoercion.Tests
