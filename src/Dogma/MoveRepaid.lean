import Dogma.MoveExpense

set_option autoImplicit false
namespace Dogma.Venue.Increase

structure Refund where
  account : Statement
  giver : Person
  recipient : Person
  currency : Key
  amount : Nat
  deriving Repr, DecidableEq

def related (k : Statement) (y : Item Refund) :=
  y.deal==k.deal && y.uid != k.uid && y.uid != k.what.change.uid &&
  k.time.earlier y.time && y.what.account==k &&
  y.what.giver==k.what.change.what.movedBy && y.what.recipient==k.what.incurredBy &&
  y.what.currency==k.what.currency && decide (0<y.what.amount)

def Related (k : Statement) (y : Item Refund) :=
  y.deal=k.deal ∧ y.uid≠k.uid ∧ y.uid≠k.what.change.uid ∧
  k.time.earlier y.time=true ∧ y.what.account=k ∧
  y.what.giver=k.what.change.what.movedBy ∧ y.what.recipient=k.what.incurredBy ∧
  y.what.currency=k.what.currency ∧ 0<y.what.amount

theorem related_iff (k y) : related k y=true ↔ Related k y := by
  simp [related,Related,and_assoc]

def byDate (t : Moment) (ys : List (Item Refund)) := ys.filter (fun y => y.time.through t)
def received : List (Item Refund) → Nat
  | [] => 0
  | x::xs => x.what.amount+received xs
def rise (k : Statement) := k.what.actualCost-k.what.usualCost

def rest (k : Statement) (t : Moment) (ys : List (Item Refund)) :=
  let xs := byDate t ys
  if bill k t==some (k.what.change.what.movedBy,k.what.incurredBy,rise k) &&
    Trace.ordered xs && xs.all (related k) && decide (received xs≤rise k)
  then some (rise k-received xs)
  else none

theorem rest_iff (k t ys n) : rest k t ys=some n ↔
    bill k t=some (k.what.change.what.movedBy,k.what.incurredBy,rise k) ∧
    Trace.Admissible (byDate t ys) ∧ (∀ y∈byDate t ys,Related k y) ∧
    received (byDate t ys)+n=rise k := by
  simp only [rest]
  split
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,Trace.ordered_iff,List.all_eq_true,related_iff,
      decide_eq_true_eq,and_assoc] at h
    rw [Option.some.injEq]
    have _v := h.2.2.2
    exact ⟨fun g => ⟨h.1,h.2.1,h.2.2.1,by omega⟩,fun ⟨_,_,_,_g⟩ => by omega⟩
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,Trace.ordered_iff,List.all_eq_true,related_iff,
      decide_eq_true_eq,and_assoc] at h
    constructor
    · intro bad;cases bad
    · rintro ⟨a,b,c,q⟩
      exact False.elim (h ⟨a,b,c,by omega⟩)

theorem total (k t ys n) (h : rest k t ys=some n) :
    k.what.usualCost+received (byDate t ys)+n=k.what.actualCost ∧
    (∀ y∈byDate t ys,y.what.account.what.change=k.what.change) := by
  obtain ⟨u,_,all,e⟩ := (rest_iff ..).mp h
  obtain ⟨_,_,_,q,_⟩ := (bill_iff ..).mp u
  refine ⟨by omega,fun y a => ?_⟩
  rw [(all y a).2.2.2.2.1]

theorem oneReceipt (k t ys n) (h : rest k t ys=some n) (y : Item Refund)
    (a b : List (Item Refund)) (e : byDate t ys=a++y::b) :
    (∀ w∈a,w.uid≠y.uid) ∧ (∀ w∈b,w.uid≠y.uid) := by
  have ord := ((rest_iff ..).mp h).2.1
  rw [e] at ord
  clear e h
  induction a with
  | nil =>
    cases ord with
    | cons _ _ _ sep => exact ⟨by simp,fun w g => Ne.symm (sep w g).1⟩
  | cons x xs ih =>
    cases ord with
    | cons _ _ tail sep =>
      refine ⟨fun w g => ?_,(ih tail).2⟩
      rcases List.mem_cons.mp g with rfl|j
      · exact (sep y ((Joint.append).mpr (.inr (.head _)))).1
      · exact (ih tail).1 w j

end Dogma.Venue.Increase
