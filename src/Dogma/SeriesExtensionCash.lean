import Dogma.SeriesExtensionReceipt
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates

theorem once (xs : List Event) (ord : DerivedReturn.Ordered id xs)
    (x : Event) (mem : x ∈ xs) :
    xs.filter (fun e => e.id==x.id)=[x] := by
  induction ord with
  | nil => contradiction
  | @cons y ys pr _ ih =>
    cases List.mem_cons.mp mem with
    | inl eq =>
      subst x
      have k : ys.filter (fun e => e.id==y.id)=[] :=
        List.filter_eq_nil.mpr (fun e m h => (pr e m).2 ((beq_iff_eq ..).mp h).symm)
      simp [List.filter_cons,k]
    | inr m =>
      have neq : y.id≠x.id := (pr x m).2
      simp [List.filter_cons,neq,ih m]

def Posted (s : Integrated.Request) (z : Integrated.Report) (x : Transfer) (d : Day) :=
  let e := x.entry d
  let a := z.answer
  let i := s.input
  Integrated.Recorded s z ∧
  i.story.raw.events.filter (fun u => u.id==x.id)=[e] ∧
  z.ledger.history.filter (fun u => u.id==x.id)=[e] ∧
  e ∈ returns i ∧ x.mark ∈ a.receipts ∧
  (a.accounts x.source).chosen=some x.way ∧
  ∃ remaining, Revision.authorize a.principal i.evidence i.story.rules e =
    .ok ⟨x.source,x.way,x.amount,remaining⟩

theorem deposited (s z) (r : Integrated.Recorded s z) (k h) (fr : Pair.From z k h)
    (x : Transfer) (d : Day) (ev : x.entry d ∈ s.input.story.raw.events)
    (mem : x.mark ∈ h.actual.payments) :
    Posted s z x d := by
  rw [fr.2] at mem
  change x.mark ∈ z.answer.receipts.filter
    (fun a => a.source==k.source && a.path.pool==.excess) at mem
  have row := (List.mem_filter.mp mem).1
  have locked := (ProposalCheck.receipt_locks r.primary row).1
  have proof := row
  rw [ProposalCheck.receipt_list r.primary] at proof
  obtain ⟨e,inside,hit⟩ := Joint.collect.mp proof
  have same : x.id=e.id := (beq_iff_eq ..).mp (List.mem_filter.mp hit).2
  have unique := once _ (DerivedReturn.base_order r.primary) _ ev
  have hv := (List.mem_filter.mp inside).1
  have me : e ∈ s.input.story.raw.events.filter (fun t => t.id==(x.entry d).id) :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp hv).1,(beq_iff_eq ..).mpr same.symm⟩
  rw [unique] at me
  have eq : e=x.entry d := by simpa using me
  subst e
  have cash := (DerivedReturn.history_exact r.ledger _).mpr (Or.inl hv)
  refine ⟨r,unique,once _ (DerivedReturn.history_ordered r.ledger).2 _ cash,
    inside,row,locked,?_⟩
  obtain ⟨_,auth,_⟩ := DerivedReturn.row_authorized (b:=fun _ => {}) (fun _ => Nat.zero_le _)
    (accepted r.primary).2.2.1 inside
  obtain ⟨m,l,c,w,i,j,a,n,mark,fact,_,_,_,_,_,rfl⟩ := DerivedReturn.details auth
  rw [mark] at hit
  have hm : x.mark=m := by simpa using hit
  have hn : x.amount=n := (Fact.paid.inj fact).2.2.2
  subst m n
  exact ⟨_,auth⟩


theorem actualReceipt (q b z) (ok : Public.tryRepayment q b=.ok z)
    (a c) (mem : (a,c) ∈ z.histories) (x) (inside : x ∈ b.transfers) :
    ∃ u, Posted (Calendar.request (appended q b).atDays b.day) u x b.day := by
  obtain ⟨_,_,_,_,w,_,j,_,onPage,_,row,_,_,seen,_⟩ := receipt q b z ok a c mem x inside
  obtain ⟨_,_,⟨_,_,_,_,valid,coh,_⟩,_⟩ :=
    (extension_iff ..).mp ⟨z,ok,rfl,rfl,mem⟩
  obtain ⟨v,success,g⟩ :=
    (Calendar.whole _ _ valid ((Calendar.all_iff ..).mpr coh)).2.1 (b.day,w) onPage
  obtain ⟨r,recorded,_,h,eq⟩ := (Public.series_iff ..).mp success
  rw [eq] at g
  obtain ⟨_,_,_,_,entry⟩ := Series.fromEntry _ _ _ _ h g
  obtain ⟨_,_,_,fr⟩ := entry j row
  refine ⟨r,deposited _ _ recorded _ _ fr x b.day ?_ seen⟩
  change x.entry b.day ∈ Calendar.ledger q.atDays ++ b.events
  exact List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨x,inside,rfl⟩)

theorem somePayment (q b z) (ok : Public.tryRepayment q b=.ok z) :
    ∃ x ∈ b.transfers, 0<x.amount ∧ x.way=z.path ∧
      ∃ u, Posted (Calendar.request (appended q b).atDays b.day) u x b.day := by
  obtain ⟨_,_,fresh,a,c,m⟩ := positive _ _ _ ok
  have ne := fresh.1
  obtain ⟨x,w⟩ : ∃ x, x ∈ b.transfers := by
    cases h : b.transfers with
    | nil => contradiction
    | cons x _ => exact ⟨x,List.mem_cons_self ..⟩
  exact ⟨x,w,(fresh.2.2.2.2 x w).1,(fresh.2.2.2.2 x w).2.1,actualReceipt _ _ _ ok a c m x w⟩
end Dogma.Repeat.Slice.Resolution.Next
