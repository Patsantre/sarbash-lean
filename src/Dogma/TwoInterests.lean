import Dogma.RemainingCredit



set_option autoImplicit false
namespace Dogma.Redress.ForcedUse.Interests
open Delay

inductive Reading where | broad | separate | causal
  deriving DecidableEq, Repr
def scope : Reading → Exemption
  | .causal => .impossible
  | _ => .status

def report (v : Reading) (c : Calendar) (r : Interest.Relation) (n : Nat)
    (t : Moment) (reason : Bool) :=
  if c.debt==r.bond && Foreign.cashBond c.debt && c.debt.debtor != c.debt.creditor then
    some (Interest.liable (Interest.title .citation r) && use (scope v) c n t,
          sanction c n t reason && !(v==Reading.broad && creditor c n t))
  else none

theorem cumulative (v c r n t reason) : report v c r n t reason=some (true,true) ↔
    c.debt=r.bond ∧ Foreign.cashBond c.debt=true ∧ c.debt.debtor≠c.debt.creditor ∧
    Interest.Positive .citation r ∧ openAt c n t=true ∧ free (scope v) c n t=false ∧
    lateDebt c n t=true ∧ reason=true ∧ (v=.broad → creditor c n t=false) := by
  have guard (b : Bool) (q : Bool × Bool) :
      (if b then some q else none)=some (true,true) ↔ b=true ∧ q=(true,true) := by
    cases b <;> simp
  unfold report
  rw [guard]
  cases v <;> cases a : Foreign.cashBond c.debt <;>
    simp [a,Interest.title_iff,use,sanction,and_assoc]

theorem noGround (v c r n t x) : report v c r n t false≠some (x,true) := by
  unfold report; split <;> simp [sanction]

theorem impossible (v c r n t ground x y) (h : prevents c n t=true)
    (q : report v c r n t ground=some (x,y)) : x=false ∧ y=false := by
  obtain ⟨a,b⟩ := stopped c n t h (scope v) ground
  unfold report at q
  split at q
  · simp [a,b] at q
    exact q
  cases q

theorem allInterest (c r n t ground x y) (h : creditor c n t=true)
    (q : report .broad c r n t ground=some (x,y)) : x=false ∧ y=false := by
  unfold report at q
  split at q
  · next ok =>
    have cash := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).1).2
    simp [use,scope,free,h,cash] at q
    exact q
  cases q

namespace Trial
open DefaultTime RemainingCredit RemainingCredit.Trials
open Fault.Trials (day)
def offer (blocked : Bool) :=
  let b := {tender 60 with noOtherWay:=blocked}
  b.blocked.head?.bind (fun g => certified true b (fun _ => 0) (day 5) g ⟨40,100⟩ (day 11))
def loan (c : Calendar) : Interest.Relation :=
  ⟨c.debt,.household,.household,.loan,.silent,.includeFee⟩
def test (v : Reading) (stuck ground : Bool) (n:=40) :=
  (offer stuck).bind (fun c => report v c (loan c) n (day 10) ground)
def unrelated (thing : Bool) :=
  (offer false).bind fun c =>
    let b := if thing then {c.debt with object:=.thing 1} else {c.debt with deal:=18}
    let z := {c with debt:=b}
    report .separate z (if thing then loan z else loan c) 40 (day 10) true

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
theorem examples :
    test .broad false true=some (false,false) ∧
    test .separate false true=some (false,true) ∧
    test .causal false true=some (true,true) ∧
    test .causal false false=some (true,false) ∧
    test .separate true true=some (false,false) ∧
    test .causal true true=some (false,false) ∧
    test .causal false true 39=some (false,false) ∧
    unrelated true=none ∧ unrelated false=none := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Redress.ForcedUse.Interests
