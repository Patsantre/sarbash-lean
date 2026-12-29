import IntegratedLink
set_option autoImplicit false
namespace Revision.Integrated
open Life Life.Ledger Mixed
variable {s : Request} {p : Policy} {z : Report} {j : EventId}




def Supports (a : Answer) (pick : EventId → Option Path) : Prop :=
  (∀ j q, confirmed a.principal a.evidence j = some q → pick j = some q) ∧
  (∀ xs ys, a.receipts = xs ++ ys → ∀ m ∈ xs, pick m.source = some m.path)

theorem Recorded.supports (v : Recorded s z) : Supports z.answer z.answer.choice := by
  refine ⟨fun _ _ h => ProposalCheck.honored v.primary h,?_⟩
  intro xs ys cut m mem
  have key := (ProposalCheck.receipt_locks v.primary (m := m)
    (by rw [cut]; exact List.mem_append_of_mem_left _ mem)).1
  rw [Answer.choice,key];rfl

theorem common_plan (ok : evaluate s p = .ok z) :
    z.hasPlan = true ↔ ∃ π pick, PlanCheck.Compatible z.answer π ∧
      PlanCheck.Across s.input z.answer π ∧ Supports z.answer pick := by
  have v := (graph.mp ok).1
  rw [v.plan]
  exact ⟨fun ⟨π,h,k⟩ => ⟨π,_,h,k,v.supports⟩, fun ⟨π,_,h,k,_⟩ => ⟨π,h,k⟩⟩

def internal (l : Line) : Bool :=
  match l.flow with | .reimbursement .. => true | _ => false

private theorem external_only (ls : List Line) :
    total Line.credited (ls.filter fun l => !internal l) = total Line.credited ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    unfold internal at ih
    cases h : l.flow <;>
      simp [internal,h,List.filter_cons,total,ih,Line.credited,Line.received,Line.cash,Line.offset]




theorem principal (ok : evaluate s p = .ok z) :
    Model.evaluate (principalInput s.input.story) = .ok z.answer.principal ∧
    z.answer.principal.book.remaining +
      total Line.credited (z.answer.principal.book.entries.filter fun l => !internal l) =
      s.input.story.raw.terms.principal := by
  have h := (accepted (graph.mp ok).1.primary).1
  refine ⟨h,?_⟩
  rw [external_only]
  have v := (Model.graph ..).mp h
  have bal := (evaluate_sound v.money).1.balance.allocation
  rw [← ((Timeline.prepare_iff ..).mp v.prepared).2.2] at bal
  exact bal



theorem same_principal {t : Request} {q : Policy} {w : Report}
    (ok : evaluate s p = .ok z) (other : evaluate t q = .ok w)
    (same : principalInput s.input.story = principalInput t.input.story) :
    z.answer.principal = w.answer.principal := by
  have h := (principal ok).1
  rw [same] at h
  exact Except.ok.inj (h.symm.trans (principal other).1)




theorem resource (ok : evaluate s p = .ok z) (j : EventId) :
    let b := z.answer.principal.book
    let paid := (z.answer.accounts j).paid
    let direct := DerivedReturn.received
      (DerivedReturn.payments s.input.story.rules z.answer.events j .refund)
    let derived := (z.query j).balance.returned
    direct + derived ≤ paid ∧ paid ≤ b.cost j .excess ∧
    b.reimbursed j .credited ≤ b.cost j .credited ∧
    b.reimbursed j .credited + paid ≤ b.cost j .credited + b.cost j .excess := by
  have h := (graph.mp ok).1
  have both := DerivedReturn.shared_limit h.ledger j
  have base := (PlanCheck.state h.primary).sound.within j .credited
  exact ⟨both.1,both.2,base,Nat.add_le_add base both.2⟩

theorem one_expense (ok : evaluate s p = .ok z) {l : Line}
    (hit : z.answer.principal.book.lookup j = some l) :
    z.answer.principal.book.reimbursed j .credited + (z.answer.accounts j).paid ≤ l.amount := by
  have once := (PlanCheck.state (graph.mp ok).1.primary).sound.once
  have le := (resource ok j).2.2.2
  rw [E.exactCost once hit .credited,E.exactCost once hit .excess,E.value,E.value,(line_bounds l).2.1] at le
  apply Nat.le_trans le
  cases h : l.flow <;> simp [Line.received,Line.cash,Line.offset,h,Nat.min_le_right]

theorem one_posting (ok : evaluate s p = .ok z) {r : DerivedReturn.Payout}
    (m : r ∈ z.ledger.posted) :
    (∀ e ∈ s.input.story.raw.events, e.id ≠ r.id) ∧
    (∀ k ∈ s.input.story.rules.reimbursements, k.payment ≠ r.id ∧ k.source ≠ r.id) := by
  obtain ⟨_,place⟩ := (DerivedReturn.graph.mp (graph.mp ok).1.ledger).slot_of_mem m
  exact ⟨place.fresh,place.unmarked⟩

theorem exhausted (ok : evaluate s p = .ok z) {r : DerivedReturn.Payout}
    (zero : (z.query r.source).balance.dueToDebtor = some 0)
    (seen : r.day ≤ s.input.story.raw.asOf)
    (tail : List DerivedReturn.Payout) (q : Policy) (w : Report) :
    evaluate {s with payouts := s.payouts ++ r :: tail} q ≠ .ok w :=
  fun next => DerivedReturn.no_more (graph.mp ok).1.ledger zero seen tail _
    (graph.mp next).1.ledger

theorem offsets (ok : evaluate s p = .ok z) {xs ys : List Event}
    (cut : visible (principalInput s.input.story).raw = xs ++ ys) :
    (∀ k st, s.input.offsets.statements k = some st → Notice.spent s.input.offsets k xs ≤ st.declared) ∧
    (∀ k t, s.input.offsets.titles k = some t → B.used s.input.offsets.papers k xs ≤ t.face) :=
  ⟨fun _ _ => offset_bound (graph.mp ok).1.primary cut,
    fun _ _ => title_bound (graph.mp ok).1.primary cut⟩



theorem same_evening {t : Request} (ok : evaluate s p = .ok z)
    (frame : t.input = FilingReview.replace s.input t.input.story.raw.events)
    (seen : visible t.input.story.raw = visible s.input.story.raw)
    (offers : t.base.offers = s.base.offers)
    (docs : t.visibleDocs = s.visibleDocs)
    (paid : DerivedReturn.observed t.input.story.raw.asOf t.payouts =
      DerivedReturn.observed s.input.story.raw.asOf s.payouts) :
    evaluate t p = .ok z ↔ FilingReview.Admissible t.input ∧
      DerivedReturn.checkRows (DerivedReturn.slot t.input) [] t.payouts = none := by
  obtain ⟨v,pass⟩ := graph.mp ok
  have w := DerivedReturn.graph.mp v.ledger
  constructor
  · intro next
    have a := DerivedReturn.graph.mp (graph.mp next).1.ledger
    exact ⟨FilingReview.admissible a.run,a.structural⟩
  · rintro ⟨legal,slots⟩
    have base : Revision.evaluate t.input = .ok z.answer := by
      rw [frame] at legal ⊢
      apply (FilingReview.same_evening v.primary _).mpr legal
      exact (congrArg (fun i : Input => visible i.story.raw) frame.symm).trans seen
    have terms := congrArg (fun i : Input => i.story.raw.terms) frame
    have rules : t.input.story.rules = s.input.story.rules :=
      by rw [frame];rfl
    have money : FilingReview.payments t.input = FilingReview.payments s.input := by
      unfold FilingReview.payments returns
      rw [seen,rules]
    refine graph.mpr ⟨⟨DerivedReturn.graph.mpr ⟨base,w.terms.trans terms.symm,
      w.rules.trans rules.symm,w.rows.trans paid.symm,slots,w.paid⟩,v.issues,
      by rw [offers,v.offers],v.money.trans money.symm,by rw [docs,v.docs]⟩,pass⟩

end Revision.Integrated
