import Dogma.OwnDutyProof
import Dogma.EstateTrials
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
namespace Dogma.Personal.Transfer.Inheritance.OwnDuty.Trials
open Dogma.Personal.Transfer.Inheritance.Trial
open Collateral.Trial (matter)

def due : Moment := ⟨2,0⟩
def unpaid := matter 10 6 0
def clash := {unpaid with payment:={unpaid.payment with i:={unpaid.payment.i with id:=7}}}
def ask (b : Collateral.Case) (e := Evidence.no) (t := due) :=
  inspect b data t .uncovered e

theorem beforePay :
    suit unpaid data due=some ⟨1,2,100,7,.money 1,6⟩ ∧
    Collateral.titleOf unpaid=none ∧ ask unpaid=.ok [(.regular,some 6)] ∧
    ask (matter 10 6 5)=ask unpaid ∧ ask unpaid .no ⟨1,9⟩=.ok [(.regular,none)] ∧
    ask unpaid .unknown=.ok [(.regular,some 6),(.statute,some 0)] ∧
    ask unpaid .yes=.ok [(.statute,some 0)] ∧
    ask (subsidiary unpaid)=.ok [(.pact,some 0)] := by
  repeat' first | apply And.intro | rfl

theorem distinction :
    own clash data due=some ⟨1,2,7,7,.money 1,6⟩ ∧
    base clash data due .uncovered .no=none ∧
    suit clash data due=none ∧ ask clash=.error .duplicate ∧
    base unpaid data due .uncovered .conflict=some [] ∧
    ask unpaid .conflict=.error .conflict ∧
    inspect unpaid {data with defaultAt:=none} due .uncovered .no=.error .unavailable ∧
    ask thin=.error .mismatch := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Inheritance.OwnDuty.Trials
