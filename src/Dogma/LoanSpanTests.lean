import Dogma.LoanSpan
import Dogma.LoanDemandTests
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 16000
namespace Dogma.Personal.Period.Span.Loan.Check
open Days
open Accelerate.LoanDemand.Test (withInterest amount inFault time)
def terms : Link :=
  ⟨DemandTime.b,jan.serial,jan,3,⟨2024,1,9,by decide⟩,100,30,none⟩
def submit (d p : Nat) (k:=DemandTime.Clock.presentation) (start:=Moment.mk 3 1)
    (q:=5) (f:=withInterest) (v:=Applies.both) (a:=terms) (early:=true) :=
  let e : Event := .step ⟨⟨100,7,20,30,jan.serial+d,.suit⟩,p⟩
  (examine v k f time (amount f start q) a).map fun r =>
    let s : Settings := {earlyEffective:=early}
    (r.1.capital,r.1.interest,bound (cal false) s r.2-jan.serial,
      Span.live (cal false) s true r.2 [e] (jan.serial+390))

theorem dates :
    submit 3 1=some (60,5,374,false) ∧ submit 3 2=some (60,5,374,true) ∧
    submit 3 2 .receipt ⟨4,2⟩=some (60,5,374,false) ∧
    submit 4 3 .receipt ⟨4,2⟩=some (60,5,374,true) ∧
    submit 374 1=some (60,5,374,true) ∧ submit 375 0=some (60,5,374,false) ∧
    submit 374 1 .presentation ⟨3,1⟩ 5 withInterest .both terms false=some (60,5,374,true) ∧
    submit 374 1 .presentation ⟨3,1⟩ 0 inFault=none ∧
    submit 374 1 .presentation ⟨3,1⟩ 0 inFault .worsening=some (60,0,374,true) ∧
    submit 374 1 .presentation ⟨3,1⟩ 5 withInterest .both {terms with due:=feb}=none ∧
    submit 374 1 .presentation ⟨3,1⟩ 5 withInterest .both
      {terms with original:={terms.original with debtor:=12}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Period.Span.Loan.Check
