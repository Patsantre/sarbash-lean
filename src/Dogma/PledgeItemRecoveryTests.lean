import Dogma.PledgeItemRecovery
import Dogma.PledgeItemTests
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
namespace Dogma.Personal.Transfer.Collateral.Damage.Assets.Tests

def expect (n : Nat) : Statement := ⟨Reliance.Sample.expected n,.yes⟩
def answer (i : Input) (u : Bill) (a : Statement) (m := Reliance.Measure.shortfall)
    (d := End.exclusive) :=
  (read d u .start Lost.law i .allClaims a m).map fun z =>
    (z.pair.before.toNew,z.pair.after.toNew,z.relief,z.left)
def byAmount (n : Nat) (m := Reliance.Measure.shortfall) :=
  answer removed instrument (expect n) m

theorem expectedShare :
    byAmount 5=[(5,2,3,2)] ∧ byAmount 5 .damage=[(5,2,3,2)] ∧
    byAmount 3=[(5,2,1,4)] ∧ byAmount 3 .damage=[(5,2,3,2)] ∧
    byAmount 0=[(5,2,0,5)] ∧ byAmount 0 .damage=[(5,2,0,5)] ∧
    answer restored (contract ⟨2,1⟩) (expect 5)=[(5,5,0,5)] ∧
    answer rented (contract ⟨2,1⟩) (expect 5) .shortfall .inclusive=[(5,2,3,2)] := by
  repeat' first | apply And.intro | rfl

def issue (g : Reliance.Expectation → Reliance.Expectation) :=
  answer removed instrument ⟨g (expect 5).paper,.yes⟩

theorem evidence :
    issue (fun x => {x with holder:=3})=[] ∧
    issue (fun x => {x with instrument:=101})=[] ∧
    issue (fun x => {x with deal:=12})=[] ∧
    issue (fun x => {x with security:=8})=[] ∧
    issue (fun x => {x with forDate:=⟨1,2⟩})=[] ∧
    issue (fun x => {x with confirmed:=⟨1,0⟩})=[] ∧
    issue (fun x => {x with confirmed:=⟨1,1⟩})=[(5,2,3,2)] ∧
    issue (fun x => {x with confirmed:=⟨2,2⟩})=[] ∧
    answer removed instrument {expect 5 with reasonable:=.unknown}=[] ∧
    answer removed instrument {expect 5 with reasonable:=.conflict}=[] ∧
    answer {removed with facts:={removed.facts with waived:=true}} instrument (expect 5)=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Collateral.Damage.Assets.Tests
