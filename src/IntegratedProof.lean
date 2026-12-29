import Integrated
set_option autoImplicit false
namespace Revision.Integrated
open Life Life.Ledger Mixed
variable {s : Request} {p : Policy} {z : Report} {i : Input}
  {a : Answer} {xs : List ProposalCheck.Offer}


structure Recorded (s : Request) (z : Report) : Prop where
  ledger : DerivedReturn.evaluate s.input s.payouts = .ok z.ledger
  issues : z.planIssues = PlanCheck.diagnose z.answer
  offers : z.offers = ProposalCheck.rows s.base.offers z.answer
  money : z.money = FilingReview.payments s.input
  docs : z.documents = s.visibleDocs.map (entry z.ledger z.money s.visibleDocs)

theorem Recorded.primary (v : Recorded s z) :
    Revision.evaluate s.input = .ok z.answer := (DerivedReturn.graph.mp v.ledger).run

theorem Recorded.exact (v : Recorded s z) : assemble s z.ledger v.ledger = z := by
  rcases z with ⟨l,is,os,rs,ds⟩
  obtain ⟨ok,a,b,c,d⟩ := v
  simp only [Report.answer] at a b c d
  subst is os ds rs
  rfl

theorem graph :
    evaluate s p = .ok z ↔ Recorded s z ∧ z.passes p = true := by
  constructor
  · unfold evaluate
    split
    · simp
    next y ok =>
      unfold publish
      split
      · next good =>
        intro h
        cases Except.ok.inj h
        exact ⟨⟨ok,rfl,rfl,rfl,rfl⟩,good⟩
      · simp
  · rintro ⟨v,good⟩
    unfold evaluate
    split
    · next err h => rw [v.ledger] at h; contradiction
    next y h =>
      have eq : y = z.ledger := Except.ok.inj (h.symm.trans v.ledger)
      subst y
      rw [v.exact,publish,if_pos good]

theorem journal_iff : evaluate s journal = .ok z ↔ Recorded s z := by
  rw [graph]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

theorem policy_iff :
    evaluate s p = .ok z ↔ evaluate s journal = .ok z ∧ z.passes p = true := by
  rw [graph,journal_iff]

theorem refusal (v : Recorded s z) :
    evaluate s p = .error (.checks p z) ↔ z.passes p = false := by
  unfold evaluate
  split
  · next err h => rw [v.ledger] at h; contradiction
  next y h =>
    have eq : y = z.ledger := Except.ok.inj (h.symm.trans v.ledger)
    subst y
    rw [v.exact]
    cases good : z.passes p <;> simp [publish,good]

theorem history_error {e : DerivedReturn.Error}
    (bad : DerivedReturn.evaluate s.input s.payouts = .error e) (p : Policy) :
    evaluate s p = .error (.history e) := by
  unfold evaluate
  split <;> simp_all

theorem original_error {e : Revision.Error}
    (bad : Revision.evaluate s.input = .error e) (p : Policy) :
    evaluate s p = .error (.history (.primary e)) :=
  history_error (DerivedReturn.primary_error bad _) p

theorem Recorded.plan (v : Recorded s z) :
    z.hasPlan = true ↔ ∃ π, PlanCheck.Compatible z.answer π ∧ PlanCheck.Across s.input z.answer π := by
  rw [Report.hasPlan,v.issues,← PlanCheck.one_plan v.primary]
  cases PlanCheck.diagnose z.answer <;> simp [List.isEmpty]

theorem Recorded.unsupported (v : Recorded s z) (r : PlanCheck.Issue) :
    r ∈ z.planIssues ↔ PlanCheck.Unconfirmed z.answer r := by
  rw [v.issues,PlanCheck.mem_iff v.primary]

theorem Recorded.choices (v : Recorded s z) :
    z.offersOK = true ↔ ProposalCheck.Valid s.base.offers z.answer := by
  rw [Report.offersOK,v.offers,ProposalCheck.passes_iff]

theorem Recorded.registry (v : Recorded s z) :
    z.offers.map ProposalCheck.Row.offer = s.base.offers ∧
    z.answer.evidence.select = ProposalCheck.select s.base.offers := by
  rw [v.offers]
  exact ⟨ProposalCheck.preserved ..,congrArg Evidence.select (accepted v.primary).2.2.2.2⟩

theorem controlled :
    z.filingsOK = true ↔ z.filings.check .checkBalance = .ok () := by
  simp [Report.filingsOK,FilingReview.check_iff,Report.filings,List.all_eq_true]

theorem strict_agrees (ok : evaluate s strict = .ok z) :
    evaluate s journal = .ok z ∧
    ∀ j reading, (z.query j).regress.effect .checkBalance reading =
      (z.query j).regress.effect .journal reading := by
  obtain ⟨j,h⟩ := policy_iff.mp ok
  simp only [Report.passes,strict,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  exact ⟨j,FilingReview.agree (controlled.mp h.2)⟩

theorem observed (ok : Revision.evaluate i = .ok a) (keys : List ProposalCheck.Key) :
    observe i keys = .ok ⟨a,PlanCheck.diagnose a,ProposalCheck.legacy a keys⟩ := by
  rw [observe,ok]; rfl


theorem projection (s : Request) (empty : s.payouts = []) :
    (evaluate s journal).map Report.answer =
      (Revision.evaluate s.input).mapError (fun e => Error.history (.primary e)) := by
  cases h : Revision.evaluate s.input with
  | error e =>
    rw [original_error h]; rfl
  | ok a =>
    have run := DerivedReturn.empty h
    rw [← empty] at run
    let b := assemble s _ run
    have v : Recorded s b := ⟨run,rfl,rfl,rfl,rfl⟩
    rw [journal_iff.mpr v]
    rfl

theorem migration (h : ProposalCheck.Encodes i xs) :
    (evaluate (migrate i xs h) journal).map Report.answer =
      (Revision.evaluate i).mapError (fun e => Error.history (.primary e)) := by
  rw [projection (migrate i xs h) rfl]
  have same : (migrate i xs h).input = i := (ProposalCheck.restored h).1
  rw [same]

end Revision.Integrated
