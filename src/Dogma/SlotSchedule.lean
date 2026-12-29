import Dogma.SlotPerformance




set_option autoImplicit false
namespace Dogma.Fulfilment.Slots
open Instalments.Schedule

def daily (f : File) (limit : Nat) : Nat → List Nat → List Slot
  | _, [] => []
  | i, n::ns => ⟨n,⟨f.start+i,0⟩,⟨f.start+i,limit⟩⟩ :: daily f limit (i+1) ns

theorem history_exact {f limit i ns c o t ds xs} (b : o.claim = f.debt)
    (q : ∀ x ∈ xs, Good c o x)
    (h : Matched .quoted o t ds (daily f limit i ns) xs) :
    Valid f .overall i ns (xs.map paper) [] := by
  induction ns generalizing i xs with
  | nil =>
    simp only [daily] at h
    cases h
    exact .done ..
  | cons n ns ih =>
    simp only [daily] at h
    cases h with
    | next z m =>
      have a := (q _ (List.mem_cons_self ..)).1
      rw [b] at a
      have k := due (.next z m)
      have j := z.2.2.2.2.1
      refine .next ?_ ?_ z.2.1 (ih (fun x u => q x (.tail _ u)) m)
      · simpa [Qualifies,targets,Owes,paper] using a
      · simp only [Moment.through_iff] at k j
        unfold paper
        omega

theorem delivered_order {p t c} (h : Proper c p t) :
    Trace.Admissible ((delivered p t).map paper) := by
  have keep (xs : List Piece) (k : Trace.Admissible (xs.map paper)) :
      Trace.Admissible ((xs.filter fun x => x.event.received).map paper) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      simp only [List.map] at k
      cases k with
      | cons _ _ a b =>
        cases e : x.event.received with
        | false => simpa [List.filter,e] using ih a
        | true =>
          simp [List.filter,e]
          refine .cons _ _ (ih a) ?_
          intro y m
          obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
          exact b _ (List.mem_map.mpr ⟨_,(List.mem_filter.mp n).1,rfl⟩)
  exact keep (entries p t) h.2.2.2.2.1

theorem on_schedule {v c p t f limit ds b}
    (ok : applies f = true) (debt : p.terms.claim = f.debt)
    (h : answer v c p t ⟨p.terms,daily f limit 0 f.parts⟩ ds = some (.proper b)) :
    process f .overall ((delivered p t).map paper) = some [] := by
  obtain ⟨⟨_,_,q,m⟩,_⟩ := (proper_basis ..).mp h
  exact (result ..).mpr ⟨ok,delivered_order (c:=c) q,history_exact debt q.2.2.2.2.2.2.1 m⟩

theorem mismatched {v c p t f limit ds b}
    (ok : applies f = true) (debt : p.terms.claim = f.debt)
    (gap : process f .overall ((delivered p t).map paper) ≠ some []) :
    answer v c p t ⟨p.terms,daily f limit 0 f.parts⟩ ds ≠ some (.proper b) :=
  fun h => gap (on_schedule ok debt h)

end Dogma.Fulfilment.Slots
