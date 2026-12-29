import IntegratedDocuments



set_option autoImplicit false
namespace Revision.Integrated
open Life Life.Ledger Mixed FilingReview
variable {s : Request} {z : Integrated.Report} {j : EventId}
  {r : DerivedReturn.Payout} {g : DerivedReturn.Ground}
  {front rest : List DerivedReturn.Payout}

private theorem amounts (p : Model.Rules) (es : List Event)
    (real : ∀ e ∈ es, ∃ m x y w n, marks p e = [m] ∧ e.fact = .paid x y w n)
    (j : EventId) (d : Day) (o : Nat) :
    let rs := regressOnly (preceding d o (fromSource j (receipts p es)))
    let events := (es.filter (DerivedReturn.linked p j .repeatRegress)).filter (earlier d o)
    rs.map Receipt.event = events ∧ totalPaid rs = DerivedReturn.received events := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨m,x,y,w,n,key,cash⟩ := real e (.head _)
    specialize ih (fun a h => real a (.tail _ h))
    simp only [regressOnly,preceding,fromSource,receipts] at ih
    by_cases src : m.source = j <;> by_cases path : m.path = .repeatRegress <;>
      cases t : earlier d o e <;>
      simp [regressOnly,preceding,fromSource,receipts,List.filterMap,readReceipt,
        DerivedReturn.linked,key,cash,src,path,List.filter_cons,t,totalPaid,
        DerivedReturn.received,DerivedReturn.amount,ih.1,ih.2]


theorem same_receipts (v : Recorded s z) (r : DerivedReturn.Payout) :
    let rs := regressOnly (prior s.input r.source r.day r.order)
    let events := DerivedReturn.payments s.input.story.rules
      (DerivedReturn.prior z.answer.events r) r.source .repeatRegress
    rs.map Receipt.event = events ∧ totalPaid rs = DerivedReturn.received events := by
  rw [DerivedReturn.prior,DerivedReturn.payments_filter,(accepted v.primary).2.2.2.1]
  apply amounts
  intro e m
  obtain ⟨_,auth,_⟩ := DerivedReturn.row_authorized (b := fun _ => {}) (fun _ => Nat.zero_le _)
    (accepted v.primary).2.2.1 m
  obtain ⟨tag,_,c,w,_,_,_,n,mark,fact,_⟩ := DerivedReturn.details auth
  exact ⟨tag,c.debtor,c.holder,w,n,mark,fact⟩

private theorem previous (v : Recorded s z)
    (cut : z.ledger.posted = front ++ r :: rest) :
    z.ledger.posted.filter (fun q => earlier r.day r.order q.event) = front := by
  have ord : DerivedReturn.Ordered DerivedReturn.Payout.event z.ledger.posted := by
    have a := DerivedReturn.graph.mp v.ledger
    rw [a.rows]
    exact a.input_order.1.filter _
  rw [cut] at ord ⊢
  clear cut
  induction front with
  | nil =>
    cases ord with
    | cons late _ =>
      have none : rest.filter (fun q => earlier r.day r.order q.event) = [] := by
        apply List.filter_eq_nil.mpr
        intro q m
        have lt : earlier q.day q.order r.event = true := (late q m).1
        simp only [earlier,DerivedReturn.Payout.event,Bool.or_eq_true,Bool.and_eq_true,
          beq_iff_eq,decide_eq_true_eq] at lt ⊢
        simp only [Day] at lt ⊢
        omega
      rw [List.nil_append,List.filter_cons_of_neg]
      · exact none
      · simp [earlier,DerivedReturn.Payout.event]
  | cons x xs ih =>
    cases ord with
    | cons early later =>
      have prior : earlier r.day r.order x.event = true :=
        (early r (List.mem_append_of_mem_right _ (.head _))).1
      rw [List.cons_append,List.filter_cons,if_pos prior]
      exact congrArg (List.cons x) (ih later)



theorem before_payout (v : Recorded s z)
    (cut : z.ledger.posted = front ++ r :: rest) :
    ∃ g rs, DerivedReturn.Posted s.input z.ledger front r g ∧
      rs.map Receipt.event = g.receipts ∧ totalPaid rs = g.face ∧
      z.before r.source r.day r.order =
        some ⟨⟨r.debt,r.source,r.payee,r.payer,g.face,rs⟩,
          DerivedReturn.spent r.source front,g.face - DerivedReturn.spent r.source front⟩ ∧
      0 < r.amount ∧ r.amount ≤ g.face - DerivedReturn.spent r.source front := by
  obtain ⟨g,h⟩ := DerivedReturn.provenance v.ledger cut
  let rs := regressOnly (prior s.input r.source r.day r.order)
  have eq : rs.map Receipt.event = g.receipts := (same_receipts v r).1.trans h.strict.rows.symm
  have paid : totalPaid rs = g.face :=
    (same_receipts v r).2.trans ((congrArg DerivedReturn.received h.strict.rows.symm).trans h.strict.total)
  refine ⟨g,rs,h,eq,paid,?_,h.positive,?_⟩
  · let a := audit s.input z.answer []
    have run : FilingReview.run s.input [] = .ok a := attached v.primary []
    have link : a.fullBefore r.source r.day r.order =
        some ⟨r.debt,r.source,r.payee,r.payer,g.face,rs⟩ :=
      (full_before_iff run).mpr ⟨h.visible,_,_,h.full.satisfied,h.strict.positive,paid,
        by rw [h.debt,h.toDebtor,h.fromCreditor];rfl⟩
    have same : z.filings.fullBefore r.source r.day r.order =
        a.fullBefore r.source r.day r.order := by
      simp only [Report.filings,v.money];rfl
    rw [Report.before,previous v cut,same,link];rfl
  · have le := h.bound
    simp only [Money] at *
    omega



theorem accrued (v : Recorded s z) (basis : (z.query j).balance.basis = .ok g) :
    (z.query j).regress.effect .journal .receipt1238 =
      .accrued g.debtor s.input.story.raw.terms.creditor g.face ∧
    (z.query j).balance.dueToSurety = some 0 ∧
    ∃ n, (z.query j).balance.dueToDebtor = some n ∧
      (z.query j).balance.returned + n = g.face := by
  obtain ⟨full,due,_,rest⟩ := DerivedReturn.balances (j := j) v.ledger basis
  refine ⟨?_,due,rest⟩
  have run := attached v.primary []
  have pick : z.answer.choice j = some .repeatRegress :=
    title_requires_choice (y := z.answer) (q := .repeatRegress) rfl full.satisfied
  have paid : (z.query j).regress.received = g.face := by
    have eq : (z.query j).regress.received =
        ((onAccepted s.input z.answer v.primary []).report j).received := by
      simp only [Report.query,Report.filings,v.money];rfl
    exact eq.trans ((received_when_chosen run pick).trans full.paid)
  have terms : z.answer.principal.h.terms = s.input.story.raw.terms := by
    rw [← ((Timeline.prepare_iff ..).mp
      ((Model.graph ..).mp (accepted v.primary).1).prepared).2.2];rfl
  exact receipt_iff.mpr ⟨_,_,full.satisfied,rfl,congrArg Terms.creditor terms.symm,rfl,
    by rw [paid];exact full.allRows.positive,paid⟩

end Revision.Integrated
