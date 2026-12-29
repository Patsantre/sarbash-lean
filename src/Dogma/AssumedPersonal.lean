import Dogma.AssumedAged


set_option autoImplicit false
namespace Dogma.Assumption.Defence.Aged
open Obligations.DebtAssumption

inductive Personal where | commonOnly | before | through deriving DecidableEq
def carries (v : Personal) (t d : Time) :=
  match v with
  | .commonOnly => false
  | .before => t.before d
  | .through => !d.before t

theorem limit (v : Personal) (t d : Time) :
    (carries v t d=true ↔
       (v=.before ∧ t.before d=true) ∨ (v=.through ∧ d.before t=false)) ∧
    (carries .before t d≠carries .through t d ↔ t=d) := by
  constructor
  · cases v <;> simp [carries]
  unfold carries
  cases u : t.before d <;> cases w : d.before t <;>
    cases t <;> cases d <;> simp [Obligations.Surety.Moment.before] at u w ⊢ <;> omega

theorem prior (f : Defence.File) (g : Defence.Objection) (c u : Time)
    (r : Running Key Person f.debt.claim.quantity) (d : Decision) (s : Time)
    (ne : f.agreement.ref.incoming ≠ f.agreement.ref.original)
    (ok : f.atTime c u=.ok (r,d)) (start : d.effective=some s)
    (src : g.basis=.individual f.agreement.ref.original) :
    f.canInvoke f.agreement.ref.incoming g c u=.ok true ↔
      Available f g d c ∧ carries .before g.arose s=true := by
  simp [Obligations.DebtAssumption.File.canInvoke,Available,ok,ne,Ne.symm ne,src,start,
    Option.any,bind,Except.bind,pure,Except.pure,Bool.and_eq_true,and_assoc,carries]
  <;> (repeat' split) <;> simp_all [and_assoc]
  all_goals (repeat' intro) <;> simp_all

theorem moments :
    carries .commonOnly ⟨3,9⟩ ⟨4,0⟩=false ∧
    carries .before ⟨3,9⟩ ⟨4,0⟩=true ∧
    carries .before ⟨4,0⟩ ⟨4,0⟩=false ∧
    carries .through ⟨4,0⟩ ⟨4,0⟩=true ∧
    carries .through ⟨4,1⟩ ⟨4,0⟩=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Defence.Aged
