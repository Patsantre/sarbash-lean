import Dogma.PurposeOfFine
import Dogma.FaultTrials
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 13000
namespace Dogma.Forfeit.Law.File.Source.Purpose.Check
open Redress (Breach)
open Redress.Fault.Trials (day yes)
open Obligations.Penalty (Selected Tariff)

def debt : Bond := ⟨17,40,8,.agreement,1,2,.doAct,.thing 9,1⟩
def incident (k : Breach) : Redress.Fault.File :=
  {Redress.Fault.Trials.file true yes yes 6 with breach:=⟨debt,day 4,k⟩}
def rate (n : Nat) : Tariff := ⟨n,0,none⟩
def paper (consent : Bool) : Writing.Offer :=
  ⟨⟨1,consent⟩,⟨2,true⟩,[(debt,.quality)],.signed,.signed,true,rate 7,true⟩
def enact9 : Statute := ⟨debt,.quality,rate 9,.no⟩
def provision : Provision := ⟨304,enact9⟩
def why : Reason := ⟨304,enact9,8,.yes⟩
def file (accept : Bool) (s := enact9) (k := Breach.defective) : Page :=
  ⟨.author,⟨some s,some (paper accept),.established,day 2,none,1⟩,
    ⟨debt,day 4,[],[]⟩,⟨incident k,1,false⟩,day 6⟩
def nine : Selected := ⟨.statute,rate 9⟩
def seven : Selected := ⟨.contract,rate 7⟩

theorem scope :
    issue (file false) .law=some nine ∧ issue (file false) .agreement=none ∧
    issue (file true) .law=some nine ∧ issue (file true) .agreement=some seven ∧
    issue (without (file false)) .law=none ∧ issue (without (file false)) .agreement=none ∧
    issue (without (file true)) .agreement=some seven ∧
    issue (file false {enact9 with cause:=.delay}) .law=none ∧
    issue (file false {enact9 with subject:={debt with key:=18}}) .law=none ∧
    issue (file false enact9 .missing) .law=none := by
  repeat' first | apply And.intro | rfl

theorem attribution :
    explained (file false) provision why=some (nine,8) ∧
    explained (file false) provision {why with citation:=305}=none ∧
    explained (file false) provision {why with wording:={enact9 with minimum:=rate 7}}=none ∧
    explained (file false) provision {why with publicAim:=.unknown}=none ∧
    explained (file false) provision {why with interest:=9}=some (nine,9) ∧
    explained (without (file false)) provision why=none ∧
    explained (file false enact9 .missing) provision why=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Forfeit.Law.File.Source.Purpose.Check
