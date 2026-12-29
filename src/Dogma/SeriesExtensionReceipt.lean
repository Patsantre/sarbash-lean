import Dogma.SeriesExtensionSound
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates

theorem included (m : Nat) (ns : List Nat) (a : m ∈ ns) : m ≤ ns.foldr Nat.add 0 := by
  induction ns with
  | nil => contradiction
  | cons k ks ih =>
    cases List.mem_cons.mp a with
    | inl h => subst k;exact Nat.le_add_right ..
    | inr h => exact Nat.le_trans (ih h) (Nat.le_add_left ..)

theorem increase (b : Batch) (x : Transfer) (a : Series.Entry)
    (mem : x ∈ b.transfers) (h : Linked x a) :
    x ∈ b.forSource (origin a) ∧ x.amount≤b.credit (origin a) := by
  have taken : x ∈ b.forSource (origin a) :=
    List.mem_filter.mpr ⟨mem,(beq_iff_eq ..).mpr h.1⟩
  exact ⟨taken,included _ _ (List.mem_map.mpr ⟨x,taken,rfl⟩)⟩

theorem uniqueMark (q p x t) (s : Selected q p x t) (d : Day) (v : Version)
    (onPage : (d,v) ∈ t) (e) (row : e ∈ v.course)
    (m : Model.Recourse) (seen : m ∈ e.history.actual.payments) :
    m.source=origin e ∧ e.history.pick .paymentsOnly=some m.path ∧
    q.atDays.source.input.story.rules.reimbursements.filter (fun a => a.payment==m.payment)=[m] := by
  obtain ⟨_,_,_,_,valid,coh,_⟩ := s
  obtain ⟨w,ok,g⟩ :=
    (Calendar.whole _ _ valid ((Calendar.all_iff ..).mpr coh)).2.1 (d,v) onPage
  obtain ⟨z,r,_,h,eq⟩ := (Public.series_iff ..).mp ok
  rw [eq] at g
  obtain ⟨_,_,_,_,a⟩ := Series.fromEntry _ _ _ _ h g
  obtain ⟨_,_,_,fr⟩ := a _ row
  obtain ⟨src,_,one⟩ := Pair.actual _ _ _ _ r fr m seen
  exact ⟨src.trans (Pair.matchSource _ _ _ fr).2.2.1.symm,
    (Origin.payment_iff _ _ _ _ r fr _).mpr ⟨m,seen,rfl⟩,one⟩

theorem receipt (q b z) (ok : Public.tryRepayment q b=.ok z)
    (a c) (mem : (a,c) ∈ z.histories) (x) (inside : x ∈ b.transfers) :
    0<x.amount ∧ x.way=z.path ∧
    (q.atDays.source.input.story.rules.reimbursements++b.marks).filter
      (fun t => t.payment==x.id)=[x.mark] ∧
    ∃ v w i j, (Calendar.last q.atDays,v) ∈ a ∧ (b.day,w) ∈ c ∧
      i ∈ v.course ∧ j ∈ w.course ∧ Linked x i ∧ Progress q.atDays.file z.path b i j ∧
      x.mark ∈ j.history.actual.payments ∧ x.source=origin j ∧
      j.history.pick .paymentsOnly=some z.path ∧
      i.history.actual.paid+x.amount ≤ j.history.actual.paid ∧
      j.history.actual.paid≤i.history.e.claim.limit := by
  obtain ⟨fresh,_,later,_,v,w,k,n,_,linked,align,_⟩ :=
    (extension_iff ..).mp ⟨z,ok,rfl,rfl,mem⟩
  obtain ⟨pos,way,_⟩ := fresh.2.2.2.2 x inside
  obtain ⟨i,m,li⟩ := linked x inside
  obtain ⟨j,g,ch⟩ := align _ m
  obtain ⟨atS,le⟩ := increase b x i inside li
  have seen : x.mark ∈ j.history.actual.payments := by
    rw [ch.2.1]
    exact List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨x,atS,rfl⟩)
  obtain ⟨src,pick,one⟩ := uniqueMark _ _ _ _ later _ _ n j g x.mark seen
  refine ⟨pos,way,one,v,w,i,j,k,n,m,g,li,ch,seen,src,?_,?_,?_⟩
  · rw [←way];exact pick
  · rw [ch.2.2.1]
    exact Nat.add_le_add_left le _
  · rw [ch.1.2.2.2.1]
    exact ch.2.2.2.2.2.2

end Dogma.Repeat.Slice.Resolution.Next
