import Dogma.RepairShares


set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Shares

def left (xs ys : Units) := xs.filter (fun n => decide (n ∉ ys))

theorem remains (xs ys n) : n∈left xs ys ↔ n∈xs ∧ n ∉ ys := by
  simp [left,List.mem_filter]

theorem kept (xs ys) (u : EventKeys.Unique xs) :
    EventKeys.Unique (left xs ys) := by
  induction u with
  | nil => exact .nil
  | @add n ns e _ ih =>
    simp only [left,List.filter_cons]
    split
    · exact .add (fun h => e ((remains ..).mp h).1) ih
    exact ih

theorem entire (xs ys) (h : ∀ n∈xs,n ∉ ys) : left xs ys=xs := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    have q := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have m := h n (List.mem_cons_self ..)
    simp only [left,List.filter_cons,decide_eq_true m,if_true]
    exact congrArg (List.cons n) q

theorem oneOff (xs n) (u : EventKeys.Unique xs) (h : n∈xs) :
    (left xs [n]).length+1=xs.length := by
  induction u with
  | nil => cases h
  | @add k ks e _ ih =>
    rcases List.mem_cons.mp h with rfl|m
    · have q : left ks [n]=ks := entire ks [n] <| by
        intro i hi; simp; intro p; exact e (p ▸ hi)
      simp [left] at q ⊢; rw [q]
    · have a : k≠n := fun r => e (r.symm ▸ m)
      have w := ih m
      simp [left,a] at w ⊢;omega

theorem subtract (xs ys) (u : EventKeys.Unique xs) (v : EventKeys.Unique ys)
    (h : ∀ n∈ys,n∈xs) :
    (left xs ys).length + ys.length = xs.length := by
  induction v generalizing xs with
  | nil => simp [entire xs [] (by simp)]
  | @add k ks e _ ih =>
    have j := oneOff xs k u (h k (List.mem_cons_self ..))
    have m : ∀ n∈ks,n∈left xs [k] := by
      intro n hn
      refine (remains ..).mpr ⟨h n (List.mem_cons_of_mem _ hn),?_⟩
      simp;intro r; exact e (r ▸ hn)
    have a := ih _ (kept _ _ u) m
    have b : left xs (k::ks)=left (left xs [k]) ks := by
      clear a m j h u
      induction xs with
      | nil => rfl
      | cons n ns ih2 =>
        by_cases same : n=k
        · simp [left,same] at ih2 ⊢; assumption
        by_cases q : n∈ks <;> simp [left,same,q] at ih2 ⊢ <;> assumption
    rw [b,List.length_cons];omega

theorem net (xs ys) (u : EventKeys.Unique xs) (h : ∀ n∈ys,n∈xs) :
    (left xs ys).length + (once ys).length = xs.length := by
  have q := subtract xs (once ys) u (unique _) (by simpa only [member])
  simpa only [left,member] using q

end Dogma.Redress.Replacement.Repair.Shares
