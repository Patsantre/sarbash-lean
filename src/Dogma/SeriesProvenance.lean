import Dogma.SeriesResolved
import Dogma.SeriesElection
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Repeat.Slice.Resolution
open Life Life.Ledger Revision Integrated Common Series Series.Dates

def Activated (i : Calendar.Input) (p : Page) (x : Series.Entry) (q : Path) : Prop :=
  ∃ u ∈ i.offers, u.item=⟨origin x,.excess,q⟩ ∧ u.since≤p.1

theorem provenance (q u) (ok : Public.singlePlan q=.ok u)
    (t) (mem : t ∈ u.schedules) (p) (page : p ∈ t)
    (x) (entry : x ∈ p.2.course) (way : Path) (extra : way.pool=.excess) :
    (x.history.pick .paymentsOnly=some way ↔ Origin.Paid x.history way) ∧
    (x.history.pick .recorded=some way ↔
      Origin.Paid x.history way ∨ Activated q.atDays p x way) ∧
    ((x.history.pick .recorded=some way ∧ x.history.pick .paymentsOnly≠some way) ↔
      Activated q.atDays p x way ∧ ¬Origin.Paid x.history way) := by
  obtain ⟨_,_,_,valid,_⟩ := (permitted_iff ..).mp ok
  have coherent := ((schedules_iff _ _ ok _).mp mem).1
  obtain ⟨d,success,inside⟩ :=
    (Calendar.whole _ _ valid ((Calendar.all_iff ..).mpr coherent)).2.1 _ page
  obtain ⟨z,r,passed,h,eq⟩ := (Public.series_iff ..).mp success
  rw [eq] at inside
  obtain ⟨_,_,_,_,a⟩ := Series.fromEntry _ _ _ _ h inside
  obtain ⟨_,_,_,fr⟩ := a _ entry
  have key := (Pair.matchSource _ _ _ fr).2.2.1
  refine ⟨Origin.payment_iff _ _ _ _ r fr _,?_,?_⟩
  · rw [Origin.admitted _ _ _ _ r passed fr _ extra,Calendar.paths]
    unfold Activated origin
    rw [key]
  · rw [Origin.gap _ _ _ _ r passed fr _ extra,Calendar.paths]
    unfold Activated origin
    rw [key]
end Dogma.Repeat.Slice.Resolution
