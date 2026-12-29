import Dogma.CivilEndpoint
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action
open Timing Timing.Civil



inductive Clause where
  | aggregate | exactOne | atLeastOne
  deriving Repr, DecidableEq

def hit (a : Agreement) (t : Moment) (k : Clause) (e : Item Delivery) :=
  let b := a.relation.advance.claim
  match k with
  | .aggregate => Advance.hit (basis (journal a)) t (tape (journal a) t) e
  | .exactOne => b.direct e && e.time.through t && e.what.units==a.threshold
  | .atLeastOne => b.direct e && e.time.through t && decide (a.threshold ≤ e.what.units)

def Agreed (a : Agreement) (t : Moment) (k : Clause) (e : Item Delivery) :=
  match k with
  | .aggregate => Advance.Reached (basis (journal a)) t (tape (journal a) t) e
  | .exactOne => Qualifies a.relation.advance.claim e ∧ e.time.through t=true ∧
      e.what.units=a.threshold
  | .atLeastOne => Qualifies a.relation.advance.claim e ∧ e.time.through t=true ∧
      a.threshold≤e.what.units

theorem hit_iff (a t k e) : hit a t k e=true ↔ Agreed a t k e := by
  cases k <;> simp [hit,Agreed,direct_iff,Advance.hit_iff,and_assoc]

def first (a : Agreement) (t : Moment) (k : Clause) :=
  Trace.initial (hit a t k) (tape (journal a) t)
def Starts (a : Agreement) (t : Moment) (k : Clause) (e : Item Delivery) :=
  let es := tape (journal a) t
  Trace.Admissible es ∧ e ∈ es ∧ Agreed a t k e ∧
    ∀ x ∈ es, Agreed a t k x → e.time.through x.time=true

theorem first_iff (a t k e) : first a t k=some e ↔ Starts a t k e := by
  simp only [first,Starts,Trace.initial_iff,Trace.First,hit_iff]

def amount (a : Agreement) (t : Moment) :=
  volume a.relation.advance.claim t (tape (journal a) t)
def safe (a : Agreement) (t : Moment) (o : Day) :=
  permitted (journal a) t && usable o && decide (amount a t ≤ a.relation.advance.claim.units)
def Ready (a : Agreement) (t : Moment) (o : Day) :=
  AnyTerm a t o ∧ ∃ n, Received a.relation.advance.claim t (tape (journal a) t) n ∧
    n≤a.relation.advance.claim.units

theorem safe_iff (a t o) : safe a t o=true ↔ Ready a t o := by
  simp [safe,Ready,usable_iff,←admissible_iff,admissible,←received_iff,amount]

def compute (a : Agreement) (t : Moment) (o : Day) (v : ShortMonth) (k : Clause) :
    Option (Option Outcome) :=
  if safe a t o then
    some ((first a t k).map fun e => ⟨e,finish o v e.time a.count a.unit⟩)
  else none

theorem effective (a t o v k e r) :
    compute a t o v k=some (some ⟨e,r⟩) ↔
    Ready a t o ∧ Starts a t k e ∧ finish o v e.time a.count a.unit=r := by
  rw [←safe_iff,←first_iff]
  cases h : first a t k <;> cases w : safe a t o <;> simp [compute,h,w]
  intro u; rw [u]

theorem absent (a t o v k) :
    compute a t o v k=some none ↔ Ready a t o ∧ ¬∃ e, Starts a t k e := by
  simp only [←safe_iff,←first_iff]
  cases h : first a t k <;> cases w : safe a t o <;> simp [compute,h,w]

theorem invalid (a t o v k) : compute a t o v k=none ↔ ¬ Ready a t o := by
  rw [←safe_iff]
  cases h : safe a t o <;> simp [compute,h]

theorem previous (a t o v) :
    compute a t o v .aggregate =
    if amount a t ≤ a.relation.advance.claim.units then inspect a t o v else none := by
  unfold compute safe inspect
  cases g : (permitted (journal a) t && usable o) <;>
    by_cases m : amount a t ≤ a.relation.advance.claim.units <;> simp [g,m]
  rfl

end Dogma.ExchangeTime.Linked.CivilTerm.Action
