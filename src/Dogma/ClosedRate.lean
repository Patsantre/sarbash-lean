import Dogma.ClosedInterest
import Dogma.InstalmentDays
set_option autoImplicit false
namespace Dogma.Redress.ForcedUse.Bank

def period (x : Loan) (stamp : Nat → Moment) (d days : Nat) :=
  (List.range days).all fun i => (stamp (d+i)).inside x.received x.cut

def fee (v : Exemption) (x : Loan) (stamp : Nat → Moment)
    (rate : Interest.Schedule) (d days : Nat) :=
  if form x && inOrder x && period x stamp d days then
    charge v (calendar x) stamp x.relation .citation rate d days else none

theorem fee_iff (v x stamp rate d days n) :
    fee v x stamp rate d days=some n ↔
      form x=true ∧ inOrder x=true ∧
      (∀ i, i<days → (stamp (d+i)).inside x.received x.cut=true) ∧
      (∀ j, d≤j → j<d+days → (stamp j).day=j) ∧
      Interest.Positive .citation x.relation ∧
      Interest.InterestDue (capital v (calendar x) stamp) rate d days n := by
  have b : (calendar x).debt=x.relation.bond := rfl
  unfold fee
  rw [Defects.if_result,charge_iff]
  simp [period,List.all_eq_true,Overdue.Parts.range,b,and_assoc]



theorem balance (x : Loan) (i t) :
    Delay.openAt (calendar x) i t=true ↔ i<(bond x).units ∧
      ∀ p, asOf x=some p → p.time.through t=true → p.what.units≤i := by
  cases h : asOf x with
  | none => simp [Delay.openAt,calendar,h,Option.toList]
  | some p =>
    simp [Delay.openAt,calendar,h,Option.toList,Delay.Part.covers,Moment.before_iff,Moment.through_iff]
    omega

end Dogma.Redress.ForcedUse.Bank
