import Dogma.BankPurportTests
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Dogma.Guarantee.BankPurport
open Issuance Issuance.Sole Issuance.Sole.Accessory




theorem repetition (r : Reading) (x : Facts) (l : Loan) (ys : List Finding)
    (k : ∀ m, Seen {x with findings:=ys} m ↔ Seen x m) :
    let y := {x with findings:=ys}
    infer r y=infer r x ∧ qualify r y=qualify r x ∧ evaluate r y l=evaluate r x l := by
  let y := {x with findings:=ys}
  have h (m) : seen y m=seen x m :=
    Bool.eq_iff_iff.mpr ((seen_iff y m).trans ((k m).trans (seen_iff x m).symm))
  have same : scope y=scope x := rfl
  have i : infer r y=infer r x := by simp only [infer,h,same]
  have b : forRule r y=forRule r x := by simp only [forRule,i,h]
  refine ⟨i,?_,?_⟩
  · change qualify r y=_
    rw [qualify,b]; rfl
  · change evaluate r y l=_
    rw [evaluate,b]; rfl

theorem twice (r : Reading) (x : Facts) (l : Loan) :
    evaluate r {x with findings:=x.findings ++ x.findings} l=evaluate r x l := by
  have mem (a : Finding) (u v : List Finding) : a ∈ u ++ v ↔ a ∈ u ∨ a ∈ v := by
    induction u with
    | nil => simp
    | cons b ys t => simp [t,or_assoc]
  exact (repetition r x l _ (by intro m; simp [Seen,mem])).2.2

namespace Tests
def three := {quiet with findings:=[witness .undertake,witness .undertake,witness .noIntent]}
def barred := {quiet with findings:=[witness .undertake,witness .independentOnly]}
theorem conflict (r : Reading) :
    infer r three=.disputed ∧ qualify r three=none ∧
    infer r barred=.confirmed ∧ qualify r barred=none ∧
    evaluate r three (paid 41)=none ∧ evaluate r barred (paid 41)=none ∧
    evaluate r (record .undertake) (paid 41)=some (80,79) := by
  repeat' first | apply And.intro | rfl
end Tests

end Dogma.Guarantee.BankPurport
