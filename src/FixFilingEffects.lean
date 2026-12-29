import FixFilingLimits

set_option autoImplicit false
namespace Revision.FilingReview
open Life Life.Ledger Mixed
variable {i : Input} {z : Answer} {a : Audit} {fs : List Filing} {r : Row}
  {j : EventId} {l : Line} {c : Claim} {e : Event} {m : Mode} {f : Filing}
  {t : E.Enforcement} {v : Report} {h k n : Nat}

theorem selection (ok : run i fs = .ok a) (j : EventId) :
    (a.report j).regress.proposed = i.evidence.select j .excess ∧
    (a.report j).confirmedOffer = confirmed a.answer.principal i.evidence j ∧
    (a.report j).regress.chosen = a.answer.choice j ∧
    (a.report j).regress.finding = a.answer.review j .repeatRegress ∧
    (a.report j).receipts = fromSource j (payments i) := by
  have facts := (accepted (run_iff.mp ok).1).2.2.2.2
  have money := congrArg Audit.money (run_iff.mp ok).2
  rw [← facts]
  exact ⟨rfl,rfl,rfl,rfl,congrArg (fromSource j) money⟩

theorem title_iff (ok : evaluate i = .ok z) :
    (∃ t, z.review j .repeatRegress = .title c t) ↔
    ∃ l b, z.principal.book.lookup j = some l ∧
      candidate z.principal j .repeatRegress = .ok b ∧
      i.evidence.status l.event .repeatRegress = .supported ∧
      z.choice j = some .repeatRegress ∧ c = {b with recovered := (z.accounts j).paid} := by
  have facts := (accepted ok).2.2.2.2
  have base (b : Claim) (can : candidate z.principal j .repeatRegress = .ok b)
      (l : Line) (hit : z.principal.book.lookup j = some l)
      (pick : z.choice j = some .repeatRegress) :
      (∃ t, z.review j .repeatRegress = .title c t) ↔
      i.evidence.status l.event .repeatRegress = .supported ∧
        c = {b with recovered := (z.accounts j).paid} := by
    obtain ⟨_,path,zero,_⟩ := origin_exact ok can
    simp [Answer.review,can,hit,pick,Path.pool,result,Option.any,path,zero,← facts]
    split <;> simp_all [eq_comm]
  constructor
  · rintro ⟨s,title⟩
    have pick := title_requires_choice (q := .repeatRegress) rfl title
    cases can : candidate z.principal j .repeatRegress with
    | error g => simp [Answer.review,Path.pool,can] at title
    | ok b =>
      obtain ⟨l,hit,_⟩ := candidate_iff_ledger.mp can
      obtain ⟨status,claim⟩ := (base _ can l hit pick).mp ⟨s,title⟩
      exact ⟨l,b,hit,rfl,status,pick,claim⟩
  · rintro ⟨l,b,hit,can,status,pick,claim⟩
    exact (base _ can l hit pick).mpr ⟨status,claim⟩

private theorem keep_all {α : Type} {xs : List α} {p : α → Bool}
    (all : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons_of_pos _ (all x (List.mem_cons_self ..)),
      ih (fun y mem => all y (List.mem_cons_of_mem x mem))]

theorem received_when_chosen (ok : run i fs = .ok a)
    (choice : a.answer.choice j = some .repeatRegress) :
    (a.report j).received = (a.answer.accounts j).paid := by
  obtain ⟨sum,paths⟩ := account (run_iff.mp ok).1 j
  rw [Report.received,(selection ok j).2.2.2.2,← sum]
  congr 1
  apply keep_all
  intro r mem
  simp [Answer.choice,paths _ mem] at choice
  simpa using choice



theorem title_account (ok : run i fs = .ok a)
    (title : a.answer.review j .repeatRegress = .title c t) :
    a.answer.choice j = some .repeatRegress ∧ c.source = j ∧
    c.path = .repeatRegress ∧ c.limit = a.answer.principal.book.cost j .excess ∧
    0 < c.limit ∧ c.recovered = (a.report j).received ∧
    c.due + (a.report j).received = c.limit := by
  have ev := (run_iff.mp ok).1
  obtain ⟨_,b,_,can,_,choice,rfl⟩ := (title_iff ev).mp ⟨t,title⟩
  obtain ⟨src,path,_,limit,pos⟩ := origin_exact ev can
  rw [received_when_chosen ok choice]
  exact ⟨choice,src,path,limit,pos,rfl,
    Nat.sub_add_cancel (limit.symm ▸ no_overpayment ev j)⟩

theorem no_choice (a : Audit) (j : EventId) (m : Mode) (reading : Reading)
    (different : a.answer.choice j ≠ some .repeatRegress) :
    (a.report j).effect m reading = .unconfirmed (a.answer.review j .repeatRegress) := by
  have same : (a.report j).regress.finding = a.answer.review j .repeatRegress := rfl
  rw [Report.effect,same]
  cases eq : a.answer.review j .repeatRegress <;> try rfl
  exact False.elim (different (title_requires_choice (q := .repeatRegress) rfl eq))

theorem no_record (ok : run i fs = .ok a)
    (absent : ∀ f ∈ fs, f.day ≤ i.story.raw.asOf → f.source ≠ j) :
    (a.report j).filed = none ∧ (a.report j).validFiling m = none ∧
    (∀ n, (a.report j).fullFiling m n = false) := by
  have empty : (a.report j).documents = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r mem
    have w := (visible_document ok (j := j) (f := r.filing)).mp ⟨r,mem,rfl⟩
    exact absent _ w.1 w.2.1 w.2.2
  simp [Report.filed,Report.validFiling,Report.fullFiling,empty,List.isEmpty]

theorem filing_iff :
    v.effect m .filing1239 = .accrued h k n ↔
    ∃ c t, v.regress.finding = .title c t ∧ h = c.debtor ∧ k = v.creditor ∧
      n = c.limit ∧ ∃ r ∈ v.documents, r.valid m = true ∧ r.filing.amount = c.limit := by
  cases title : v.regress.finding <;> simp [Report.effect,title]
  rename_i b s
  have full : (∃ r ∈ v.documents, r.valid m = true ∧ r.filing.amount = b.limit) ↔
      v.fullFiling m b.limit = true := by
    simp [Report.fullFiling,List.any_eq_true]
  rw [full]
  cases v.fullFiling m b.limit with
  | true => simp [eq_comm]
  | false =>
    cases v.validFiling m with
    | none => simp
    | some x => cases x <;> simp

theorem receipt_iff :
    v.effect m .receipt1238 = .accrued h k n ↔
    ∃ c t, v.regress.finding = .title c t ∧ h = c.debtor ∧ k = v.creditor ∧
      n = c.limit ∧ 0 < v.received ∧ v.received = c.limit := by
  cases title : v.regress.finding <;> simp [Report.effect,title]
  split <;> try split
  all_goals simp_all [Nat.pos_iff_ne_zero,eq_comm]

theorem first_difference (title : v.regress.finding = .title c t)
    (file : v.fullFiling m c.limit = true) (noMoney : v.received = 0) :
    v.effect m .filing1239 = .accrued c.debtor v.creditor c.limit ∧
    v.effect m .receipt1238 = .pending := by
  simp [Report.effect,title,file,noMoney]

theorem partial_readings (title : v.regress.finding = .title c t)
    (file : v.fullFiling m c.limit = true) (positive : 0 < v.received)
    (someLeft : v.received < c.limit) :
    v.effect m .filing1239 = .accrued c.debtor v.creditor c.limit ∧
    v.effect m .receipt1238 = .partialReceipt v.received c.limit ∧
    v.effect m .firstReceipt = .accrued c.debtor v.creditor c.limit ∧
    v.effect m .proportional = .accrued c.debtor v.creditor v.received ∧
    v.effect m .fullReceipt = .pending := by
  simp [Report.effect,title,file,Nat.ne_of_gt positive,Nat.ne_of_lt someLeft]

theorem payment_independent (i : Input) (z : Answer) (fs gs : List Filing)
    (j : EventId) (m m' : Mode) :
    ((audit i z fs).report j).effect m .receipt1238 =
      ((audit i z gs).report j).effect m' .receipt1238 := by
  unfold Report.effect
  have same (ds : List Filing) :
      ((audit i z ds).report j).regress.finding = z.review j .repeatRegress := rfl
  rw [same,same]
  cases z.review j .repeatRegress <;> rfl

private theorem any_same {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons,List.any_cons,h x (List.mem_cons_self ..),
      ih (fun y m => h y (List.mem_cons_of_mem x m))]



theorem agree (pass : a.check .checkBalance = .ok ()) (j : EventId) (reading : Reading) :
    (a.report j).effect .checkBalance reading = (a.report j).effect .journal reading := by
  have valid (s : Row) (mem : s ∈ (a.report j).documents) :
      s.valid .checkBalance = s.valid .journal := by
    have strict := check_iff.mp pass s (mem_documents.mp mem).1
    obtain ⟨e,c,b,form,col,_⟩ := strict_iff.mp strict
    exact strict.trans (journal_iff.mpr ⟨e,c,b,form,col⟩).symm
  have f (n : Money) : (a.report j).fullFiling .checkBalance n =
      (a.report j).fullFiling .journal n :=
    any_same (fun s mem => by rw [valid s mem])
  have v : (a.report j).validFiling .checkBalance = (a.report j).validFiling .journal := by
    rw [Report.validFiling,Report.validFiling,any_same valid]
  simp only [Report.effect,f,v]

end Revision.FilingReview
