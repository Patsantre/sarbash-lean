import Dogma.PaperRouteFixed
set_option autoImplicit false
namespace Dogma.Personal.PaperRoute.Fixed

theorem between (xs ys : List (Item Delivery))
    (h : Trace.Admissible (xs ++ ys)) (i j : Item Delivery) (l : i ∈ xs) (r : j ∈ ys) :
    i.uid ≠ j.uid ∧ i.time.earlier j.time=true := by
  induction xs with
  | nil => cases l
  | cons p ps ih =>
    change Trace.Admissible (p :: (ps ++ ys)) at h
    cases h with
    | cons _ _ tail sep =>
      rcases List.mem_cons.mp l with rfl|m
      · rw [Moment.before_iff]
        exact sep j (Joint.append.mpr (Or.inr r))
      · exact ih tail m

theorem allPaid (a q c s m u n) (h : query a q c s m u n=some true) :
    (∀ i ∈ a.first, ∀ j ∈ a.next, i.uid ≠ j.uid ∧ i.time.earlier j.time=true) ∧
    total a.entries =
      (receipts q.loss a.first + receipts q.loss a.next) +
      (receipts q.fee a.first + receipts q.fee a.next) := by
  obtain ⟨⟨rfl,_,_,route⟩,_,_,⟨_,_,⟨⟨_,ne,_,tr,_⟩,_⟩,_⟩,_⟩ := (query_iff ..).mp h
  constructor
  · exact fun i l j r => between _ _ tr i j l r
  · rw [← together,← together]
    exact (splitPaid _ _ ne _ route).symm

theorem shared (a q c s v u n) (h : query a q c s (.offset v) u n=some true) :
    min (receipts q.fee a.first + receipts q.fee a.next + u) q.episode.gross +
      (receipts q.loss a.first + receipts q.loss a.next) + n ≤ q.episode.gross := by
  obtain ⟨⟨rfl,zero,_⟩,w⟩ := (query_iff ..).mp h
  have j := noDouble _ _ _ _ _ _ ((possible_iff ..).mpr w)
  simpa [Account.docket,Account.entries,Request.paidFee,Request.compensated,zero,together] using j

theorem bound (a q c s m u n) (h : query a q c s m u n=some true) :
    receipts q.loss a.first + receipts q.loss a.next + n ≤ q.episode.gross := by
  obtain ⟨⟨rfl,zero,_⟩,w⟩ := (query_iff ..).mp h
  have j := noRepeat _ _ _ _ _ _ ((possible_iff ..).mpr w)
  simpa [Account.docket,Account.entries,Request.compensated,zero,together] using j

end Dogma.Personal.PaperRoute.Fixed
