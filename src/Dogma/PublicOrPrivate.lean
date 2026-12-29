import Dogma.DepositOrdered
set_option autoImplicit false
namespace Dogma.Deposit.PolicyChoice

inductive Benefit where
  | assumed
  | title
  deriving Repr, DecidableEq

def approach (f : File) (d : Contribution) (xs : Tape) (t : Moment) (s : Sale)
    (u : Bool) (v : Benefit) (p : Policy) :=
  if sameSale f s && s.refusal.isNone then
    result f d xs t u (v==.assumed || has (part xs t) (.title s.land)) p
  else none

def HeldPrice (f d xs t s) :=
  sameSale f s=true ∧ s.refusal=none ∧ Accounted f d xs t .held

theorem three (f d xs t s u v n) :
    (approach f d xs t s u v .quotation=some .demandable ↔ HeldPrice f d xs t s) ∧
    (approach f d xs t s u v .publicUse=some .state ↔
      HeldPrice f d xs t s ∧ u=true ∧
      (v=.assumed ∨ ∃ e ∈ part xs t, e.what.move=.title s.land)) ∧
    (approach f d xs t s u v (.privateUse n)=some .demandable ↔
      HeldPrice f d xs t s ∧ u=true ∧
      ∃ e, (Trace.Admissible (part xs t) ∧ Trace.First noticeEvent (part xs t) e) ∧
        (boundary e n).earlier t=true) := by
  obtain ⟨a,b,c⟩ := compare_iff f d xs t u (v==.assumed || has (part xs t) (.title s.land)) n
  cases h : sameSale f s <;> cases q : s.refusal <;>
    simp [approach,HeldPrice,h,q,a,b,c,has_iff,waited_iff,and_assoc]

open Trials
def record (k := 80) := [advise realty,title k]
def test (xs : Tape) (pos : Nat) (p : Policy) (b := Benefit.title) (u := true) :=
  approach realty (tender realty) xs ⟨8,pos⟩ (contract false none) u b p
def both := [advise realty,act realty 3 7 1 .told,title 80]
def done := record 80 ++ [here realty,disburse realty .seller]

theorem answers :
    test (record 80) 1 .quotation=some .demandable ∧
    test (record 80) 1 .publicUse=some .state ∧
    test (record 81) 1 .publicUse=some .outside ∧
    test (record 81) 1 .publicUse .assumed=some .state ∧
    test (record 80) 1 .publicUse .title false=some .outside ∧
    test (record 80) 1 (.privateUse 2)=some .wait ∧
    test (record 80) 2 (.privateUse 2)=some .demandable ∧
    test (record 81) 2 (.privateUse 2)=some .demandable ∧
    test (record 80) 2 (.privateUse 2) .title false=some .outside ∧
    test both 2 (.privateUse 2)=some .demandable ∧
    test [act realty 3 7 1 .told,title 80] 2 (.privateUse 2)=some .wait ∧
    test [title 80] 2 (.privateUse 2)=some .wait ∧
    test done 3 .quotation=some .closed ∧ test done 3 .publicUse=some .closed ∧
    test done 3 (.privateUse 2)=some .closed := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.PolicyChoice
