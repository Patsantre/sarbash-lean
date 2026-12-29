import Dogma.SeriesExtensionAfter
import Dogma.SeriesExtensionCash
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates

theorem runs (q b z) (ok : Public.tryRepayment q b=.ok z) :
    ∃ x y, Integrated.evaluate q.atDays.source strict=.ok x ∧
      Integrated.evaluate (extend q.atDays.source b) strict=.ok y := by
  obtain ⟨_,_,_,a,c,h⟩ := positive _ _ _ ok
  obtain ⟨_,first,last,_⟩ := (extension_iff ..).mp ⟨z,ok,rfl,rfl,h⟩
  obtain ⟨_,_,_,_,_,_,_,x,_,_,r,k,_⟩ := first
  obtain ⟨_,_,_,_,_,_,_,y,_,_,s,l,_⟩ := last
  exact ⟨x,y,Integrated.graph.mpr ⟨r,k⟩,Integrated.graph.mpr ⟨s,l⟩⟩

theorem tape (q b z) (ok : Public.tryRepayment q b=.ok z) :
    Life.visible (extend q.atDays.source b).input.story.raw =
      Life.visible q.atDays.source.input.story.raw ++ b.events := by
  obtain ⟨_,_,h,a,c,seen⟩ := positive _ _ _ ok
  let s := q.atDays.source.input.story.raw
  let keep (d : Day) (e : Event) := e.debt==s.terms.debt && decide (e.day≤d)
  change (s.events++b.events).filter (keep b.day) =
    s.events.filter (keep (Calendar.last q.atDays))++b.events
  rw [DerivedReturn.filter_append]
  have pre : s.events.filter (keep b.day)=s.events.filter (keep (Calendar.last q.atDays)) :=
    sameFilters _ _ _ (fun e m => by
      have v : e.day≤Calendar.last q.atDays := h.2.2.1 e m
      simp [keep,v,Nat.le_trans v h.2.1])
  rw [pre]
  apply congrArg
  apply allVisible
  intro e m
  obtain ⟨x,g,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,_,_,_,paid,_⟩ := actualReceipt _ _ _ ok a c seen x g
  exact (List.mem_filter.mp (List.mem_filter.mp paid).1).2

theorem strictHistory (q b z) (ok : Public.tryRepayment q b=.ok z) (x y)
    (old : Integrated.evaluate q.atDays.source strict=.ok x)
    (next : Integrated.evaluate (extend q.atDays.source b) strict=.ok y) :
    y.history=x.history++b.events ∧ y.ledger.posted=x.ledger.posted ∧
    y.answer.events=x.answer.events++b.events ∧
    ∀ r ∈ x.history, ∀ e ∈ b.events, before r e=true ∧ e.id≠r.id := by
  obtain ⟨_,_,h,_⟩ := positive _ _ _ ok
  have a := (Integrated.graph.mp old).1
  have c := (Integrated.graph.mp next).1
  have earlier := (DerivedReturn.graph.mp a.ledger).rows.trans (priorCash _ _ _ h).1
  have later := (DerivedReturn.graph.mp c.ledger).rows.trans (priorCash _ _ _ h).2
  have same := later.trans earlier.symm
  have u := (Revision.accepted a.primary).2.2.2.1
  have v := (Revision.accepted c.primary).2.2.2.1
  have eq : y.answer.events=x.answer.events++b.events := by
    rw [u,v,tape _ _ _ ok]
  have all : ∀ r ∈ x.ledger.posted, ∀ e ∈ b.events, before r.event e=true := by
    rw [earlier]
    intro r m e t
    obtain ⟨j,k,rfl⟩ := List.mem_map.mp t
    exact ((h.2.2.2.1.1 r m).2 j k).2
  refine ⟨?_,same,eq,?_⟩
  · change DerivedReturn.weave y.answer.events y.ledger.posted=
      DerivedReturn.weave x.answer.events x.ledger.posted++b.events
    rw [same,eq,merge _ _ _ all]
  intro r m e t
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp t
  rcases (DerivedReturn.history_exact a.ledger r).mp m with v|⟨v,inList,_,rfl⟩
  · exact And.symm ((h.2.2.2.2 j k).2.2.2.2 _ (List.mem_filter.mp v).1)
  exact And.symm ((h.2.2.2.1.1 v inList).2 j k)

end Dogma.Repeat.Slice.Resolution.Next
