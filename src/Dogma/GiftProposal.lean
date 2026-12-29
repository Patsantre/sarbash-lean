import Dogma.GrossGiftReading
import Dogma.SeriesElection




set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Repeat.GiftProposal
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink



def choice (z : Integrated.Report) (π : E.Plan) (extra : EventId → Option Path) : E.Plan :=
  fun j k => match k with
    | .credited => z.answer.evidence.select j .credited <|> π j .credited
    | .excess => z.answer.choice j <|> extra j

structure Agreement (i : Integrated.Request) (z : Integrated.Report) (χ : E.Plan) : Prop where
  offered : ∀ o ∈ i.base.offers, χ o.source o.pool = some o.path
  booked : ∀ j q, z.answer.choice j = some q → χ j .excess = some q
  honored : Integrated.Supports z.answer (fun j => χ j .excess)
  paid : ∀ j k, ∀ m ∈ (z.routes j k).payments,
    m.source = j ∧ m.path.pool = k ∧ χ j k = some m.path

variable {i : Integrated.Request} {z : Integrated.Report} {π : E.Plan}

theorem strictFacts (ok : Integrated.evaluate i strict = .ok z) :
    Integrated.Recorded i z ∧ z.passes strict = true ∧
    ProposalCheck.Valid i.base.offers z.answer ∧
    ∃ π, PlanCheck.Compatible z.answer π ∧ PlanCheck.Across i.input z.answer π := by
  obtain ⟨r,p⟩ := Integrated.graph.mp ok
  refine ⟨r,p,r.choices.mp ?_,r.plan.mp ?_⟩ <;>
    simp [Integrated.Report.passes,strict] at p
  · exact p.1.2
  · exact p.1.1

theorem agreement (ok : Integrated.evaluate i strict = .ok z)
    (law : PlanCheck.Compatible z.answer π) (extra) :
    Agreement i z (choice z π extra) := by
  obtain ⟨r,p,v,_⟩ := strictFacts ok
  have booked (j q) (e : z.answer.choice j = some q) :
      choice z π extra j .excess = some q := by rw [choice,e]; rfl
  have recorded {m} (u : m ∈ z.answer.receipts) :
      z.answer.choice m.source = some m.path := by
    rw [Revision.Answer.choice,(ProposalCheck.receipt_locks r.primary u).1]; rfl
  refine ⟨?_,booked,⟨?_,?_⟩,?_⟩
  · rintro ⟨j,k,q⟩ mem
    cases k with
    | excess => exact booked j q (Origin.fromOffer i z r p j q mem)
    | credited =>
      change (z.answer.evidence.select j .credited <|> π j .credited) = some q
      have e : ProposalCheck.select i.base.offers j .credited = some q :=
        ProposalCheck.unique_iff.mp v.1 _ mem
      rw [r.registry.2,e]; rfl
  · intro j q h
    exact booked j q (ProposalCheck.honored r.primary h)
  · intro xs ys cut m t
    apply booked
    apply recorded
    rw [cut]
    exact List.mem_append_of_mem_left _ t
  · intro j k m u
    obtain ⟨a,b⟩ := List.mem_filter.mp u
    obtain ⟨s,t⟩ := (show m.source=j ∧ m.path.pool=k by
      simpa only [Bool.and_eq_true,beq_iff_eq] using b)
    refine ⟨s,t,?_⟩
    subst j
    cases k with
    | excess => exact booked _ _ (recorded a)
    | credited =>
      obtain ⟨l,g,d,w,e,_⟩ := (ProposalCheck.credited_iff _ _).mp a
      have row : E.Paid z.answer.principal.book m.source m.path := ⟨l,g,d,w,e⟩
      have locked := law.paid _ _ row
      rw [t] at locked
      rw [choice,r.registry.2,locked]
      cases sel : ProposalCheck.select i.base.offers m.source .credited with
      | none => rfl
      | some q =>
        have eq := (v.2 _ (ProposalCheck.origin sel)).2 m.path row t
        exact congrArg some eq.symm

theorem prefixes {χ} (h : Agreement i z χ) (j k xs ys)
    (cut : (z.routes j k).payments = xs ++ ys) :
    ∀ m ∈ xs, χ j k = some m.path := by
  intro m mem
  exact (h.paid j k m (cut.symm ▸ List.mem_append_of_mem_left ys mem)).2.2



theorem Agreement.attach {χ} (h : Agreement i z χ) (r : Integrated.Recorded i z)
    {s y} (same : s.base=i.base) (p : Integrated.Recorded s y) :
    y.answer=z.answer ∧ Agreement s y χ := by
  have eq : y.answer=z.answer := by
    have a := p.primary
    rw [Integrated.Request.input,same] at a
    exact Except.ok.inj (a.symm.trans r.primary)
  refine ⟨eq,?_,?_,?_,?_⟩
  · rw [same]; exact h.offered
  · rw [eq]; exact h.booked
  · rw [eq]; exact h.honored
  · intro j k m mem
    change m ∈ (ProposalCheck.view y.answer j k).payments at mem
    rw [eq] at mem
    exact h.paid j k m mem

theorem Agreement.distinct {χ} (h : Agreement i z χ) {j}
    {u w} (a : u ∈ (z.routes j .credited).payments)
    (b : w ∈ (z.routes j .excess).payments) : χ j .credited≠χ j .excess := by
  obtain ⟨_,p,r⟩ := h.paid _ _ _ a
  obtain ⟨_,q,s⟩ := h.paid _ _ _ b
  intro e
  have f := Option.some.inj (r.symm.trans (e.trans s))
  rw [f,q] at p
  contradiction



theorem principalLimit (ok : Integrated.evaluate i strict = .ok z)
    {j} (o : ProposalCheck.Offer.mk j .excess .repeatRegress ∈ i.base.offers)
    {χ} (h : Agreement i z χ) : ¬ PlanCheck.Compatible z.answer χ := by
  intro g
  obtain ⟨_,l,c,look,_⟩ := ((strictFacts ok).2.2.1.2 _ o).1
  obtain ⟨_,_,_,_,_,_,_,impossible,_⟩ :=
    g.basis j .excess .repeatRegress l look (h.offered _ o)
  exact impossible

def replaceOffers (i : Integrated.Request) (os : List ProposalCheck.Offer) :=
  {i with base:={i.base with offers:=os}}

theorem paidChoice (r : Integrated.Recorded i z) {m} (p : m ∈ z.answer.receipts) :
    z.answer.choice m.source=some m.path := by
  rw [Revision.Answer.choice,(ProposalCheck.receipt_locks r.primary p).1]
  rfl

theorem postings (r : Integrated.Recorded i z) :
    z.ledger.posted=DerivedReturn.observed i.input.story.raw.asOf i.payouts := by
  have h := r.ledger
  unfold DerivedReturn.evaluate at h
  split at h
  · contradiction
  · unfold DerivedReturn.attach at h
    split at h
    · contradiction
    · dsimp only at h
      split at h
      · contradiction
      · exact congrArg DerivedReturn.Report.posted (Except.ok.inj h).symm



theorem stable {os y} (a : Integrated.evaluate i strict=.ok z)
    (b : Integrated.evaluate (replaceOffers i os) strict=.ok y) :
    y.history=z.history ∧ y.ledger.posted=z.ledger.posted ∧
    y.money=z.money ∧ y.answer.receipts=z.answer.receipts ∧
    (∀ j, (y.query j).regress.received=(z.query j).regress.received) ∧
    ∀ m ∈ z.answer.receipts, y.answer.choice m.source=z.answer.choice m.source ∧
      y.answer.choice m.source=some m.path := by
  have x := (Integrated.graph.mp a).1
  have w := (Integrated.graph.mp b).1
  have posts : y.ledger.posted=z.ledger.posted := (postings w).trans (postings x).symm
  have cash : y.money=z.money := w.money.trans x.money.symm
  have entries : y.answer.receipts=z.answer.receipts :=
    (ProposalCheck.receipt_list w.primary).trans (ProposalCheck.receipt_list x.primary).symm
  refine ⟨?_,posts,cash,entries,?_,?_⟩
  · have same : y.answer.events=z.answer.events :=
      (Revision.accepted w.primary).2.2.2.1.trans (Revision.accepted x.primary).2.2.2.1.symm
    change DerivedReturn.weave y.answer.events y.ledger.posted = DerivedReturn.weave z.answer.events z.ledger.posted
    rw [same,posts]
  · intro j
    simp only [Integrated.Report.query,Integrated.Report.filings,FilingReview.Audit.report,
      FilingReview.Report.received,cash]
  · intro m p
    have yes := paidChoice w (entries.symm ▸ p : m ∈ y.answer.receipts)
    exact ⟨yes.trans (paidChoice x p).symm,yes⟩

end Dogma.Repeat.GiftProposal
