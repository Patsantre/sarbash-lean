import IntegratedProof

set_option autoImplicit false
namespace Revision.Integrated
open Life Life.Ledger Mixed FilingReview

variable {s : Request} {z : Integrated.Report} {d : Document} {x : Entry}
  {l : Line} {c : Claim} {j : EventId} {f : Filing}



theorem parties (v : Recorded s z)
    (lookup : z.answer.principal.book.lookup j = some l)
    (can : candidate z.answer.principal j .repeatRegress = .ok c) :
    c.source = j ∧ c.holder = s.input.story.raw.terms.surety ∧
    ∃ n, l.event.fact = .paid c.holder s.input.story.raw.terms.creditor c.debtor n := by
  have h := (accepted v.primary).1
  have st := E.calculated h
  have term : z.answer.principal.book.terms = s.input.story.raw.terms := by
    have a := (Model.graph ..).mp h
    rw [fixed_terms a.money,← ((Timeline.prepare_iff ..).mp a.prepared).2.2]; rfl
  obtain ⟨u,hit,scope,ledger⟩ := candidate_iff_ledger.mp can
  cases Option.some.inj (hit.symm.trans lookup)
  obtain ⟨w,key,⟨_,_,payer,who,att,holder,amt⟩,_,_,id,_⟩ :=
    (E.ledger_iff st.sound.balance).mp ledger
  cases Option.some.inj (key.symm.trans lookup)
  obtain ⟨surety,_,debtor,_⟩ := amt
  have own := holder (by decide)
  refine ⟨id,own.trans (surety.trans (congrArg Terms.surety term)),?_⟩
  unfold repeatScope at scope
  split at scope
  · rename_i a b p n contract fact _
    simp only [Bool.and_eq_true,beq_iff_eq] at scope
    have dest := scope.1.1.1.1.2
    simp only [attribution,fact,Option.some.injEq,Prod.mk.injEq] at att
    exact ⟨n,by rw [fact,att.1,att.2,dest,term,own,debtor]⟩
  · contradiction




def Addressed (s : Request) (l : Line) (f : Filing) : Prop :=
  f.byWhom = s.input.story.raw.terms.surety ∧
  (∃ n, l.event.fact = .paid f.byWhom s.input.story.raw.terms.creditor f.against n) ∧
  (l.event.day < f.day ∨ l.event.day = f.day ∧ l.event.order < f.order) ∧ 0 < f.amount

theorem address_iff (v : Recorded s z)
    (lookup : z.answer.principal.book.lookup f.source = some l)
    (can : candidate z.answer.principal f.source .repeatRegress = .ok c) :
    f.valid l.event c = true ↔ Addressed s l f ∧ f.amount ≤ c.limit := by
  obtain ⟨key,holder,n,fact⟩ := parties v lookup can
  simp only [Filing.valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true,
    Addressed,fact,Fact.paid.injEq]
  constructor
  · rintro ⟨⟨⟨⟨⟨_,h⟩,a⟩,early⟩,pos⟩,le⟩
    exact ⟨⟨h.trans holder,⟨n,h.symm,trivial,a.symm,rfl⟩,early,pos⟩,le⟩
  · rintro ⟨⟨_,⟨_,h,_,a,_⟩,early,pos⟩,le⟩
    exact ⟨⟨⟨⟨⟨key.symm,h.symm⟩,a.symm⟩,early⟩,pos⟩,le⟩

theorem Recorded.documents (v : Recorded s z) :
    z.documents.map Entry.document = s.visibleDocs := by
  rw [v.docs,List.map_map]
  exact List.map_id _

theorem Recorded.document (v : Recorded s z) :
    x ∈ z.documents ↔ x.document ∈ s.visibleDocs ∧
      x = entry z.ledger z.money s.visibleDocs x.document := by
  rw [v.docs,List.mem_map]
  constructor
  · rintro ⟨doc,m,rfl⟩
    exact ⟨m,rfl⟩
  · rintro ⟨m,eq⟩
    exact ⟨x.document,m,eq.symm⟩

def Position (s : Request) (z : Integrated.Report) (d : Document) : Prop :=
  (s.visibleDocs.filter (fun x => x.key == d.key)).length ≤ 1 ∧
  (∀ e ∈ z.history, ¬(d.filing.day = e.day ∧ d.filing.order = e.order)) ∧
  ((s.visibleDocs.map Document.filing).filter
      (fun f => sameTime d.filing f.day f.order)).length ≤ 1

theorem position_iff :
    (entry z.ledger z.money s.visibleDocs d).row.collision = none ↔ Position s z d := by
  let xs := z.ledger.posted.map DerivedReturn.Payout.event
  let fs := s.visibleDocs.map Document.filing
  let count := (s.visibleDocs.filter (fun x => x.key == d.key)).length
  have step : (entry z.ledger z.money s.visibleDocs d).row.collision = none ↔
      count ≤ 1 ∧ conflict xs [] d.filing = none ∧
        conflict z.answer.events fs d.filing = none := by
    change (if count > 1 then some (.duplicateDocument d.key : Problem)
      else match conflict xs [] d.filing with
        | some p => some p
        | none => conflict z.answer.events fs d.filing) = none ↔ _
    cases conflict xs [] d.filing <;> simp <;> split <;> simp_all <;> omega
  rw [step,conflict_iff,conflict_iff]
  constructor
  · rintro ⟨key,⟨new,_⟩,old,time⟩
    refine ⟨key,?_,time⟩
    intro e mem
    rcases (DerivedReturn.weave_mem ..).mp mem with m|⟨r,m,rfl⟩
    · exact old _ m
    · exact new _ (List.mem_map.mpr ⟨r,m,rfl⟩)
  · rintro ⟨key,each,time⟩
    refine ⟨key,⟨?_,by simp⟩,?_,time⟩
    · intro e mem
      exact each e ((DerivedReturn.weave_mem ..).mpr (.inr (List.mem_map.mp mem)))
    · intro e mem
      exact each e ((DerivedReturn.weave_mem ..).mpr (.inl mem))



def Fits (s : Request) (z : Integrated.Report) (d : Document) : Prop :=
  let f := d.filing
  (∃ l c, z.answer.principal.book.lookup f.source = some l ∧
      candidate z.answer.principal f.source .repeatRegress = .ok c ∧ Addressed s l f) ∧
  Position s z d ∧
  totalPaid (prior s.input f.source f.day f.order) + f.amount ≤
    z.answer.principal.book.cost f.source .excess

theorem entry_iff (v : Recorded s z) (d : Document) :
    (entry z.ledger z.money s.visibleDocs d).row.valid .checkBalance = true ↔ Fits s z d := by
  let r := (entry z.ledger z.money s.visibleDocs d).row
  have base : r.origin = basis z.answer.principal d.filing.source := rfl
  have money : r.spent = totalPaid (prior s.input d.filing.source d.filing.day d.filing.order) := by
    change totalPaid (preceding _ _ (fromSource _ z.money)) = _
    rw [v.money]; rfl
  rw [FilingReview.strict_iff]
  constructor
  · rintro ⟨e,c,b,good,col,le⟩
    obtain ⟨l,hit,rfl,can⟩ := basis_iff.mp (base.symm.trans b)
    have addr := (address_iff (f := d.filing) v hit can).mp good
    refine ⟨⟨l,c,hit,can,addr.1⟩,position_iff.mp col,?_⟩
    rw [← money,← (origin_exact v.primary can).2.2.2.1];exact le
  · rintro ⟨⟨l,c,hit,can,addr⟩,place,le⟩
    rw [← money,← (origin_exact v.primary can).2.2.2.1] at le
    exact ⟨l.event,c,base.trans (basis_iff.mpr ⟨l,hit,rfl,can⟩),
      (address_iff v hit can).mpr ⟨addr,Nat.le_trans (Nat.le_add_left ..) le⟩,
      position_iff.mpr place,le⟩

theorem Recorded.filings (v : Recorded s z) :
    z.filingsOK = true ↔ ∀ d ∈ s.visibleDocs, Fits s z d := by
  rw [Report.filingsOK,v.docs,List.all_eq_true]
  constructor
  · intro h doc m
    exact (entry_iff v doc).mp (h _ (List.mem_map.mpr ⟨doc,m,rfl⟩))
  · intro h r mem
    obtain ⟨doc,m,rfl⟩ := List.mem_map.mp mem
    exact (entry_iff v _).mpr (h _ m)

theorem policies (s : Request) (p : Policy) (z : Integrated.Report) :
    evaluate s p = .ok z ↔ evaluate s journal = .ok z ∧
      (p.plan = true → ∃ π, PlanCheck.Compatible z.answer π ∧
        PlanCheck.Across s.input z.answer π) ∧
      (p.proposals = true → ProposalCheck.Valid s.base.offers z.answer) ∧
      (p.balance = true → ∀ d ∈ s.visibleDocs, Fits s z d) := by
  rw [policy_iff]
  apply and_congr_right
  intro j
  have v := journal_iff.mp j
  rw [← v.plan,← v.choices,← v.filings]
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [Report.passes,and_assoc]

end Revision.Integrated
