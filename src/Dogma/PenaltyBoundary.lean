import Dogma.PenaltySeries
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Redress.Release.Penalty.Series
open Nature (Suit alive)
open Forfeit
theorem before (b : Bond) (xs : List (Item Delivery)) (u v : Moment) (p : u.earlier v) :
    volume b u xs ≤ volume b v (xs.filter fun e => e.time.earlier v) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    have q : e.time.through u=true → e.time.earlier v=true ∧ e.time.through v=true := by
      simp only [Moment.through_iff,Moment.before_iff] at *
      omega
    by_cases k : e.time.through u=true
    · simp only [List.filter_cons,(q k).1,if_true,volume,k,(q k).2]
      exact Nat.add_le_add_left ih _
    simp only [List.filter_cons,volume,k,false_and,if_false,Nat.zero_add]
    split
    · rw [volume];omega
    exact ih

theorem earliest (m x xs e) (h : Crosses m x xs e) (u) (p : Moment.earlier u e.time=true) :
    paid x xs u<x.fine.units :=
  Nat.lt_of_le_of_lt (before _ _ u _ p) h.2.2.2.1

theorem openThen (m x xs e) (h : Crosses m x xs e) (u) (p : Moment.earlier u e.time=true) :
    0 < (balance x.fine u (received xs)).openAmount :=
  Nat.sub_pos_of_lt (earliest _ _ _ _ h _ p)

theorem uniqueTime (m v x xs e f) (a : Crosses m x xs e) (b : Crosses v x xs f) :
    e.time=f.time := by
  rcases Moment.total e.time f.time with h|h|h
  · exact False.elim (Nat.not_lt_of_le a.2.2.2.2.1 (earliest _ _ _ _ b _ h))
  · exact h
  exact False.elim (Nat.not_lt_of_le b.2.2.2.2.1 (earliest _ _ _ _ a _ h))

theorem fixedTime {α : Type} (xs : List (Item α)) (a : Trace.Admissible xs)
    (e f) (i : e∈xs) (j : f∈xs) (d : e.time=f.time) : e=f := by
  induction a with
  | nil => contradiction
  | cons h t _ rel ih =>
    rcases List.mem_cons.mp i with rfl|hi <;> rcases List.mem_cons.mp j with rfl|hj
    · rfl
    · have w := (rel f hj).2;rw [d] at w;omega
    · have w := (rel e hi).2;rw [d] at w;omega
    exact ih hi hj

theorem one (m v x xs t as_ bs) (h : inspect m x xs t=some as_) (k : inspect v x xs t=some bs)
    (e f) (i : e∈as_) (j : f∈bs) : e=f := by
  obtain ⟨a,_,ei,et,p⟩ := (found ..).mp ⟨_,h,i⟩
  obtain ⟨_,_,fi,ft,q⟩ := (found ..).mp ⟨_,k,j⟩
  exact fixedTime _ a _ _ (List.mem_filter.mpr ⟨ei,et⟩)
    (List.mem_filter.mpr ⟨fi,ft⟩) (uniqueTime _ _ _ _ _ _ p q)

theorem liquidated (m x xs e) (h : Crosses m x xs e) (t : Moment) (a : e.time.through t) :
    balance x.fine t (received xs) = ⟨x.fine.units,0,paid x xs t-x.fine.units⟩ := by
  have le := Nat.le_trans h.2.2.2.2.1 (cut_monotone x.fine (received xs) _ _ a)
  simp [balance,paid,settle,Nat.sub_eq_zero_of_le le,Nat.min_eq_left le]

theorem exactSum (x xs e) (h : Crosses .exact x xs e) :
    Received x.fine e.time (received xs) x.fine.units := by
  exact (received_iff ..).mp (h.2.2.2.2.2.resolve_left (by decide)).symm

theorem retained (m x xs t as_) (h : inspect m x xs t=some as_) (e) (i : e∈as_)
    (u) (l : Moment.through t u=true) (z : Trace.Admissible (tape xs u)) :
    ∃ bs, inspect m x xs u=some bs ∧ e∈bs := by
  obtain ⟨_,nm,ee,et,c⟩ := (found ..).mp ⟨_,h,i⟩
  refine (found ..).mpr ⟨z,?_,ee,?_,c⟩
  · simp only [Named,Substitute.Mutual,Moment.through_iff] at nm l ⊢
    obtain ⟨a,b,c,d,p,q,r,s,g,j,k,v,w,f,⟨h,i,m,n,o,lt,u⟩,close⟩ := nm
    exact ⟨a,b,c,d,p,q,r,s,g,j,k,v,w,f,⟨h,i,m,n,o,by omega,u⟩,close⟩
  simp only [Moment.through_iff] at et l ⊢;omega
end Dogma.Redress.Release.Penalty.Series
