import IntegratedSafety
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000




namespace Revision.Integrated.Criterion
open Life
abbrev Pay := DerivedReturn.Payout


def Unlinked (i : Input) (r : Pay) : Prop :=
  ∀ l, i.story.rules.link = some l →
    l.call ≠ r.id ∧ l.policy ≠ r.id ∧ l.primary ≠ some r.id

theorem unlinked_iff (i : Input) (r : Pay) :
    (i.story.rules.link.any (fun l => l.call == r.id || l.policy == r.id ||
      l.primary == some r.id)) = false ↔ Unlinked i r := by
  unfold Unlinked
  cases i.story.rules.link <;> simp [Option.any,and_assoc]

def Place (i : Input) (front : List Pay) (r : Pay) :=
  DerivedReturn.Placed i front r ∧ Unlinked i r

theorem place (i : Input) (front : List Pay) (r : Pay) :
    DerivedReturn.slot i front r = none ↔ Place i front r := by
  constructor
  · intro h
    simp only [DerivedReturn.slot] at h
    repeat' first | contradiction | split at h
    rename_i hd hi ht hw hm
    simp [List.any_eq_true,List.all_eq_true] at hd hi ht hw hm
    refine ⟨⟨hd,hi.1,hi.2,ht.1,ht.2,hw.1,hw.2,hm.1⟩,?_⟩
    apply (unlinked_iff ..).mp
    simpa using hm.2
  · rintro ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8⟩,h9⟩
    have a : i.story.raw.events.any (fun e => e.id == r.id) = false := by simpa [← Bool.not_eq_true, List.any_eq_true] using h2
    have b : front.any (fun q => q.id == r.id) = false := by simpa [← Bool.not_eq_true, List.any_eq_true] using h3
    have c : i.story.raw.events.all (fun e => before e r.event || before r.event e) = true := by
      simpa [List.all_eq_true] using h4
    have d : front.all (fun q => before q.event r.event) = true := List.all_eq_true.mpr h5
    have e : i.story.rules.reimbursements.any
        (fun m => m.payment == r.id || m.source == r.id) = false := by simpa [← Bool.not_eq_true, List.any_eq_true] using h8
    have free := (unlinked_iff ..).mpr h9
    simp [DerivedReturn.slot,h1,h6,h7,a,b,c,d,e,free]

def Each (xs : List Pay) (P : List Pay → Pay → Prop) :=
  ∀ before r after, xs = before ++ r :: after → P before r

def Due (i : Input) (a : Answer) (front : List Pay) (r : Pay) :=
  ∃ g, DerivedReturn.Founded i.story.raw.terms i.story.rules
      (a.events.filter fun e => Life.before e r.event) r.source g ∧
    r.settledBy = g.closing.id ∧ r.payee = g.debtor ∧ 0 < r.amount ∧
    DerivedReturn.spent r.source front + r.amount ≤ g.face

def money (s : Request) (a : Answer) (rs : List Pay) : DerivedReturn.Report :=
  ⟨a,s.input.story.raw.terms,s.input.story.rules,rs⟩




structure BaseFacts (i : Input) (a : Answer) : Prop where
  valid : validate i = none
  core : Model.Derivation (principalInput i.story) a.principal
  offsets : ∀ u e v who amount, visible (principalInput i.story).raw = u ++ e :: v →
    e.fact = .offsetApplied who amount →
      ∃ k b, Notice.Valid (principalInput i.story) i.offsets u e who amount k b
  payments : settle a.principal i.evidence i.story.rules (fun _ => {}) (returns i) = .ok a.accounts
  facts : a.evidence = i.evidence
  events : a.events = visible i.story.raw
  receipts : a.receipts = (returns i).bind (marks i.story.rules)

theorem base_iff {i : Input} {a : Answer} : Revision.evaluate i = .ok a ↔ BaseFacts i a := by
  constructor
  · intro ok
    obtain ⟨core,offs,pay,events,facts⟩ := accepted ok
    exact ⟨(FilingReview.admissible ok).1,(Model.graph ..).mp core,Notice.check_iff.mp offs,
      pay,facts,events,ProposalCheck.receipt_list ok⟩
  · intro v
    have old := (Model.graph ..).mpr v.core
    have offsets := Notice.check_iff.mpr v.offsets
    rw [Revision.evaluate,v.valid]
    dsimp only
    rw [old,offsets]
    dsimp only
    rw [v.payments,← v.events,← v.receipts]
    exact congrArg Except.ok (by rw [← v.facts])

structure History (s : Request) (a : Answer) (rs : List Pay) : Prop where
  main : BaseFacts s.input a
  rows : rs = s.payouts.filter (fun r => decide (r.day ≤ s.input.story.raw.asOf))
  structureOK : Each s.payouts (Place s.input)
  transfers : Each rs (Due s.input a)

theorem history (s : Request) (a : Answer) (rs : List Pay) :
    DerivedReturn.evaluate s.input s.payouts = .ok (money s a rs) ↔ History s a rs := by
  rw [DerivedReturn.graph]
  constructor
  · intro v
    refine ⟨base_iff.mp v.run,v.rows,?_,?_⟩
    · intro l r k h
      apply (place ..).mp
      simpa using (DerivedReturn.checked_iff ..).mp v.structural l r k h
    · intro l r k h
      exact DerivedReturn.permit_iff.mp (v.at_row l k h)
  · intro v
    refine ⟨base_iff.mpr v.main,rfl,rfl,v.rows,?_,?_⟩
    · apply (DerivedReturn.checked_iff ..).mpr
      intro l r k h
      rw [List.nil_append]
      exact (place ..).mpr (v.structureOK l r k h)
    · apply (DerivedReturn.checked_iff ..).mpr
      intro l r k h
      rw [List.nil_append]
      exact DerivedReturn.permit_iff.mpr (v.transfers l r k h)



def Allow (s : Request) (p : Policy) (a : Answer) (rs : List Pay) :=
  History s a rs ∧
  (p.plan = true → ∃ π, PlanCheck.Compatible a π) ∧
  (p.proposals = true → ProposalCheck.Valid s.base.offers a) ∧
  (p.balance = true → ∀ d ∈ s.visibleDocs, Fits s ⟨money s a rs,[],[],[],[]⟩ d)

theorem issued (s : Request) (p : Policy) (a : Answer) (rs : List Pay) :
    (∃ z, Integrated.evaluate s p = .ok z ∧ z.answer = a ∧ z.ledger.posted = rs) ↔
      Allow s p a rs := by
  constructor
  · rintro ⟨z,ok,rfl,rfl⟩
    obtain ⟨ok0,plan,offers,acts⟩ := (policies ..).mp ok
    have v := journal_iff.mp ok0
    have core := DerivedReturn.graph.mp v.ledger
    have same : money s z.answer z.ledger.posted = z.ledger := by
      unfold money
      rw [← core.terms,← core.rules]
      rfl
    refine ⟨(history ..).mp (by rw [same]; exact v.ledger),?_,offers,?_⟩
    · intro q
      obtain ⟨π,k,_⟩ := plan q
      exact ⟨π,k⟩
    · intro q d m
      rw [same]
      exact acts q d m
  · rintro ⟨h,plan,offers,acts⟩
    have run := (history ..).mpr h
    let z := assemble s (money s a rs) run
    have v : Recorded s z := ⟨run,rfl,rfl,rfl,rfl⟩
    refine ⟨z,(policies ..).mpr ⟨journal_iff.mpr v,?_,offers,acts⟩,rfl,rfl⟩
    intro q
    apply v.plan.mp
    have empty := (PlanCheck.empty_iff_compatible v.primary).mpr (plan q)
    rw [Report.hasPlan,v.issues,empty]
    rfl



theorem every_slot {s : Request} {p : Policy} {z : Report}
    (ok : evaluate s p = .ok z) : Each s.payouts (Place s.input) :=
  ((issued s p z.answer z.ledger.posted).mp ⟨z,ok,rfl,rfl⟩).1.structureOK

end Revision.Integrated.Criterion
