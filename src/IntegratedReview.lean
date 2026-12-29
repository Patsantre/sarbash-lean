import IntegratedDocuments



set_option autoImplicit false
namespace Revision.Integrated
open Life Life.Ledger Mixed



structure Routes where
  proposed : List Path
  payments : List Model.Recourse
  paid : Money
  deriving Repr, DecidableEq

def Report.routes (z : Report) (j : EventId) (k : Pool) : Routes :=
  let view := ProposalCheck.view z.answer j k
  ⟨ProposalCheck.paths (z.offers.map ProposalCheck.Row.offer) j k,view.payments,view.paid⟩




structure FilingStatus where
  anyValidForm : Option Bool
  problems : List (Nat × Option FilingReview.Problem)
  atFiling : FilingReview.Effect
  atReceipt : FilingReview.Effect
  dueToDebtor : Option Money
  deriving Repr, DecidableEq

def Report.filingStatus (z : Report) (j : EventId) : FilingStatus :=
  let v := z.query j
  ⟨v.regress.validFiling .checkBalance,
    v.documents.map (fun d => (d.key,d.row.problem .checkBalance)),
    v.regress.effect .checkBalance .filing1239,
    v.regress.effect .checkBalance .receipt1238,v.balance.dueToDebtor⟩

variable {s : Request} {p : Policy} {z : Report} {j : EventId} {m : Model.Recourse}


theorem proposed_paths (ok : evaluate s p = .ok z) (j : EventId) (k : Pool) :
    (z.routes j k).proposed = ProposalCheck.paths s.base.offers j k := by
  simp only [Report.routes,(graph.mp ok).1.registry.1]



theorem credited_path :
    m ∈ (z.routes j .credited).payments ↔ m.source = j ∧ m.path.pool = .credited ∧
      ∃ l ∈ z.answer.principal.book.entries, ∃ d reason,
        l.flow = .reimbursement m.source m.path d reason ∧ l.event.id = m.payment := by
  simp only [Report.routes,ProposalCheck.view,ProposalCheck.payments,List.mem_filter,
    ProposalCheck.credited_iff,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun ⟨x,y,w⟩ => ⟨y,w,x⟩, fun ⟨y,w,x⟩ => ⟨x,y,w⟩⟩

theorem excess_path (ok : evaluate s p = .ok z) :
    m ∈ (z.routes j .excess).payments ↔ m.source = j ∧ m.path.pool = .excess ∧
      m ∈ (returns s.input).bind (marks s.input.story.rules) := by
  simp only [Report.routes,ProposalCheck.view,ProposalCheck.payments,List.mem_filter,
    ProposalCheck.receipt_list (graph.mp ok).1.primary,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun ⟨x,y,w⟩ => ⟨y,w,x⟩, fun ⟨y,w,x⟩ => ⟨x,y,w⟩⟩


theorem refused_journal {q : Policy} (bad : evaluate s p = .error (.checks q z)) :
    p = q ∧ evaluate s journal = .ok z ∧ z.passes p = false := by
  unfold evaluate at bad
  split at bad
  · cases bad
  next l h =>
    unfold publish at bad
    split at bad
    · contradiction
    next failed =>
      cases bad
      exact ⟨rfl,journal_iff.mpr ⟨h,rfl,rfl,rfl,rfl⟩,Bool.eq_false_iff.mpr failed⟩



theorem duplicate_key (ok : evaluate s p = .ok z) {d : Entry} (m : d ∈ z.documents)
    (many : (s.visibleDocs.filter fun x => x.key == d.key).length > 1) :
    d.row.collision = some (.duplicateDocument d.key) ∧ z.filingsOK = false := by
  have eq := ((graph.mp ok).1.document.mp m).2
  have col : d.row.collision = some (.duplicateDocument d.key) := by
    have e := congrArg (fun x : Entry => x.row.collision) eq
    simp only [entry,Entry.document,if_pos many] at e
    exact e
  refine ⟨col,Bool.eq_false_iff.mpr fun pass => ?_⟩
  have yes := List.all_eq_true.mp pass d m
  have no := (FilingReview.strict_iff.mp yes)
  obtain ⟨_,_,_,_,free,_⟩ := no
  rw [col] at free
  contradiction

end Revision.Integrated
