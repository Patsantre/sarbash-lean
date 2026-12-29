import Dogma.SeriesProof
set_option autoImplicit false
namespace Dogma.Repeat.Common.Series
open Life Life.Ledger Mixed Revision Integrated

structure Answer where
  expenses : List History
  readings : List Version
  deriving Repr, DecidableEq

def view (z : Integrated.Report) (f : File) :=
  (inspect z f).map (fun hs => Answer.mk hs (versions f hs))

theorem view_iff (z f d) :
    view z f=.ok d ↔ inspect z f=.ok d.expenses ∧ d.readings=versions f d.expenses := by
  cases d; cases g : inspect z f <;> simp [view,g,Except.map,eq_comm]
  rintro rfl; rfl

end Dogma.Repeat.Common.Series
namespace Dogma.Public
open Life Life.Ledger Mixed Revision Integrated Repeat Repeat.Common

def series (i : Integrated.Request) (v : Policy) (f : Series.File) :=
  (evaluate (.prior i v) : Except Integrated.Error Integrated.Report).map fun z => Series.view z f

theorem series_iff (i v f d) :
    series i v f=.ok (.ok d) ↔
      ∃ z, Integrated.Recorded i z ∧ z.passes v=true ∧ Series.inspect z f=.ok d.expenses ∧
          d.readings=Series.versions f d.expenses := by
  simp only [series,prior,← Series.view_iff,← and_assoc,← Integrated.graph]
  cases e : Integrated.evaluate i v <;> simp [e,Except.map]

theorem oneSeries (i f d) (ok : series i strict f=.ok (.ok d)) :
    ∃ z π pick debt,
      evaluate (.prior i strict)=.ok z ∧
      PlanCheck.Compatible z.answer π ∧ PlanCheck.Across i.input z.answer π ∧
      Integrated.Supports z.answer pick ∧
      duty z f.discharge=some debt ∧
      f.costs.map Pair.Cost.source=Series.sources z debt ∧
      Series.sources z debt≠[] ∧ Series.inspect z f=.ok d.expenses ∧
      ∀ u, u ∈ d.readings ↔
        u.course.map Series.Entry.history=d.expenses ∧ Series.Consistent f u.course ∧
        u.available=Series.joint f u.course := by
  obtain ⟨z,r,k,v,m⟩ := (series_iff ..).mp ok
  have good := Integrated.graph.mpr
    (show Integrated.Recorded i z ∧ z.passes strict=true from ⟨r,k⟩)
  have plan : z.hasPlan=true := by
    simp [Integrated.Report.passes,strict] at k; exact k.1.1
  obtain ⟨π,p,h,g,s⟩ := (Integrated.common_plan good).mp plan
  obtain ⟨debt,a,t,b,_⟩ := (Series.inspect_iff ..).mp v
  rw [m]
  exact ⟨z,π,p,debt,good,h,g,s,a,b,t,v,Series.versions_iff f _⟩

theorem noEmpty (i v f d) (ok : series i v f=.ok (.ok d)) (u) (e : u ∈ d.readings) :
    u.course≠[] ∧ u.course.map Series.origin=f.costs.map Pair.Cost.source ∧
    Series.nowPaid u.course≤Series.limits u.course ∧
    ∀ p, p ∈ u.available ↔ ∀ a ∈ u.course, Series.Available f a p := by
  obtain ⟨z,_,_,t,m⟩ := (series_iff ..).mp ok
  rw [m] at e
  obtain ⟨debt,a,tags,n,_⟩ := Series.fromEntry _ _ _ _ t e
  obtain ⟨y,b,_,list,_⟩ := (Series.inspect_iff ..).mp t
  have same := Option.some.inj (a.symm.trans b)
  obtain ⟨_,c,j⟩ := (Series.versions_iff ..).mp e
  exact ⟨n,by rw [tags,list,same],(Series.money _ _ c).1,fun p =>
    by rw [j,Series.joint_iff]; exact ⟨fun h => h.2,fun g => ⟨n,g⟩⟩⟩

theorem sameActual (i v f d) (ok : series i v f=.ok (.ok d)) (u) (e : u ∈ d.readings)
    (a b : Series.Entry) (x : a ∈ u.course) (y : b ∈ u.course) (h : Series.origin a≠Series.origin b)
    (m n : Model.Recourse) (p : m ∈ a.history.actual.payments) (q : n ∈ b.history.actual.payments) :
    m.payment≠n.payment ∧ (f.unit=.together → m.path=n.path) := by
  obtain ⟨z,r,_,k,w⟩ := (series_iff ..).mp ok
  rw [w] at e
  exact Series.disjoint r k e a b x y h m n p q

end Dogma.Public
