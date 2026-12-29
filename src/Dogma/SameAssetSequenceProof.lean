import Dogma.SameAssetSequence
set_option autoImplicit false
namespace Dogma.Reserve.SameAsset.Sequence
open Refunds (Case)

theorem conserved {h n b z} (ok : SequenceOf h n b z) :
    b.cash+b.freed=h.initial.file.funding.sent+b.added ∧ 0<b.cash ∧
    z.shortfall+z.account.detail.used=h.initial.file.due.amount ∧
    z.account.detail.used+z.account.detail.toOther+z.account.detail.held+
      z.account.paid+z.account.remaining+b.freed=h.received.what.units+b.added ∧
    z.obtained≤z.account.detail.used := by
  obtain ⟨w,_,_,p,_,_,a⟩ := ok
  have t := Steps.funds ((Steps.reports ..).mpr p)
  obtain ⟨d,k,y⟩ := conservation ((answer_iff ..).mpr a)
  have e := w.1.2.2.2.2.2.2
  refine ⟨t.1,Nat.lt_of_le_of_lt (Nat.zero_le _) t.2,d,?_,y⟩
  rw [k,e]
  exact t.1

theorem noReuse {h n b z} (ok : SequenceOf h n b z) :
    (∀ c ∈ h.transfers, h.received.uid≠c.uid) ∧
    (∀ a ∈ Refunds.atTime h.finalReturns h.seen, h.received.uid≠a.uid) ∧
    (∀ c ∈ h.transfers, ∀ a ∈ Refunds.atTime h.finalReturns h.seen, c.uid≠a.uid) := by
  have sep (xs ys : List Key) (w : EventKeys.Unique (xs++ys)) :
      ∀ i ∈ xs, i ∉ ys := by
    induction xs with
    | nil => simp
    | cons k xs ih =>
      cases w with
      | add i u =>
        intro j e m
        rcases List.mem_cons.mp e with rfl|r
        · exact i (List.mem_append_of_mem_right _ m)
        exact ih u j r m
  have q := ok.1.2.2.2.2.2.1
  unfold ids at q
  cases q with
  | add i u =>
    exact ⟨fun c m e => i (List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨c,m,e.symm⟩)),
      fun a m e => i (List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨a,m,e.symm⟩)),
      fun c j a m e => sep _ _ u c.uid (List.mem_map.mpr ⟨c,j,rfl⟩) (List.mem_map.mpr ⟨a,m,e.symm⟩)⟩

def asAsset (h : History) (a : Thing) : History :=
  {h with
    initial:=restate h.initial a,
    received:={h.received with what:={h.received.what with asset:=a}},
    transfers:=movements h.initial.file a h.transfers,
    finalReturns:=returns h.initial.file a h.finalReturns}

private theorem eventSame (e : Steps.Entry) (a b) :
    event (edit (move a b) e) = event e := by
  cases e with
  | mk u d t y => cases y <;> rfl

theorem identity (h a) : ids (asAsset h a) = ids h := by
  simp only [ids,asAsset,Refunds.atTime,returns,movements,filter_edit,List.map_map]
  rfl

theorem windowTransfer {h} (ok : Window h) (a : Thing) : Window (asAsset h a) := by
  obtain ⟨⟨r,d,t,g,m,_,k⟩,u,v,j,l,s,y,x⟩ := ok
  refine ⟨⟨r,d,t,g,m,rfl,k⟩,u,v,j,l,by rw [identity];exact s,?_,?_⟩
  · intro e i
    obtain ⟨b,q,rfl⟩ := List.mem_map.mp i
    rw [eventSame]
    exact y b q
  intro e i
  simp only [asAsset,Refunds.atTime,returns,filter_edit] at i
  obtain ⟨b,q,rfl⟩ := List.mem_map.mp i
  exact x b q

theorem transfer {h n b z} (ok : SequenceOf h n b z) (a : Thing) (legal : Transferable a) :
    close (asAsset h a) {n with asset:=exchange h.initial.file.pact.asset a n.asset}=some (b,z) := by
  obtain ⟨w,i,o,p,d,e,u⟩ := ok
  have t := (InKind.sameSteps ..).mpr ⟨i,o,p⟩
  have changes : InKind.changes (asAsset h a).initial.file h.terms
      (asAsset h a).transfers h.untilChange=some b :=
    (changes_transfer i legal h.terms h.transfers).trans t
  have q := (InKind.sameSteps ..).mp changes
  have c := ((InKind.sameReturns ..).mp ((reference_iff ..).mpr u.1)).1
  have no : (remaining h.initial b).redirect=.none := w.2.2.1
  apply (close_iff ..).mpr
  refine ⟨windowTransfer w a,q.1,q.2.1,q.2.2,d,e,(answer_iff ..).mp ?_⟩
  exact (assess_transfer c no legal h.finalReturns n).trans ((answer_iff ..).mpr u)

end Dogma.Reserve.SameAsset.Sequence
