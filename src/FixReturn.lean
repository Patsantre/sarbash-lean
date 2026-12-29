import FixReturnFull
import FixReturnHistory
set_option autoImplicit false
namespace Revision.DerivedReturn
open Life Life.Ledger Mixed

variable {i : Input} {z : Report} {j : EventId} {g : Ground}
  {xs front rest : List Payout} {r : Payout}



theorem permit_iff {t : Terms} {p : Model.Rules} {es : List Event} :
    permit t p es front r = none ↔
      ∃ g, Founded t p (prior es r) r.source g ∧
        r.settledBy = g.closing.id ∧ r.payee = g.debtor ∧ 0 < r.amount ∧
        spent r.source front + r.amount ≤ g.face := by
  unfold permit
  constructor
  · intro h
    split at h
    · contradiction
    next g ok =>
      repeat' first | contradiction | split at h
      rename_i key who nz le
      exact ⟨g,founded.mp ok,by simpa using key,by simpa using who,Nat.pos_of_ne_zero nz,Nat.le_of_not_gt le⟩
  · rintro ⟨g,b,key,who,pos,bound⟩
    rw [founded.mpr b]
    simp [key,who,Nat.ne_of_gt pos,Nat.not_lt.mpr bound]

private theorem check_next (test : List Payout → Payout → Option Fault)
    (past xs : List Payout) (r : Payout) (clear : checkRows test past xs = none) :
    checkRows test past (xs ++ [r]) = none ↔ test (past ++ xs) r = none := by
  induction xs generalizing past with
  | nil =>
    cases h : test past r <;> simp [checkRows,h]
  | cons x xs ih =>
    rw [checkRows] at clear
    split at clear
    · contradiction
    next allowed =>
      rw [List.cons_append,checkRows,allowed]
      simpa [List.append_assoc] using ih _ clear




theorem append_iff (ok : evaluate i xs = .ok z) (vis : r.day ≤ i.story.raw.asOf) :
    evaluate i (xs ++ [r]) = .ok {z with posted := z.posted ++ [r]} ↔
      slot i xs r = none ∧ ∃ g,
        Founded i.story.raw.terms i.story.rules (prior z.primary.events r) r.source g ∧
        r.settledBy = g.closing.id ∧ r.payee = g.debtor ∧ 0 < r.amount ∧
        spent r.source z.posted + r.amount ≤ g.face := by
  have v := graph.mp ok
  have next := check_next _ _ _ r v.structural
  have paid := check_next _ _ _ r v.paid
  rw [List.nil_append] at next paid
  rw [v.terms,v.rules,permit_iff] at paid
  rw [graph,← next,← paid]
  constructor
  · intro h
    exact ⟨h.structural,by rw [← v.terms,← v.rules]; exact h.paid⟩
  · rintro ⟨slots,clear⟩
    refine ⟨v.run,v.terms,v.rules,?_,slots,?_⟩
    · simp [v.rows,observed,filter_append,vis]
    · rw [← v.terms,← v.rules] at clear
      exact clear


structure Posted (i : Input) (z : Report) (front : List Payout)
    (r : Payout) (g : Ground) : Prop where
  full : Full i z.primary r.source g
  strict : Founded i.story.raw.terms i.story.rules (prior z.primary.events r) r.source g
  visible : r.day ≤ i.story.raw.asOf
  debt : r.debt = i.story.raw.terms.debt
  fromCreditor : r.payer = i.story.raw.terms.creditor
  toDebtor : r.payee = g.debtor
  last : r.settledBy = g.closing.id
  positive : 0 < r.amount
  bound : spent r.source front + r.amount ≤ g.face

theorem provenance (ok : evaluate i xs = .ok z)
    (cut : z.posted = front ++ r :: rest) : ∃ g, Posted i z front r g := by
  have v := graph.mp ok
  have m : r ∈ z.posted := by rw [cut]; exact List.mem_append_of_mem_right _ (.head _)
  obtain ⟨_,slot⟩ := v.slot_of_mem m
  obtain ⟨g,h,key,who,pos,bound⟩ := permit_iff.mp (v.at_row _ _ cut)
  have full := full_of_filter v.run (fun e => before e r.event) (founded.mpr h)
  exact ⟨g,full,h,(v.visible_iff.mp m).2,slot.debt,slot.payer,who,key,pos,bound⟩

theorem witness (ok : evaluate i xs = .ok z) (m : r ∈ z.posted) :
    ∃ front g, Posted i z front r g := by
  obtain ⟨front,rest,cut⟩ := Compare.A.split_mem m
  exact ⟨front,provenance ok cut⟩



theorem Posted.chain (h : Revision.evaluate i = .ok z.primary)
    (v : Posted i z front r g) (e : Event) (m : e ∈ g.receipts) :
    e ∈ Life.visible i.story.raw ∧ before g.expense e = true ∧ before e r.event = true ∧
    e.fact = .paid r.payee i.story.raw.terms.surety r.payee (amount e) ∧
    0 < amount e ∧ marks i.story.rules e = [⟨e.id,r.source,.repeatRegress⟩] := by
  obtain ⟨mem,lt,paid,pos,mark⟩ := v.full.transfers h m
  rw [v.strict.rows] at m
  have early := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp m).1).1).2
  rw [v.toDebtor,← (accepted h).2.2.2.1]
  exact ⟨mem,lt,early,paid,pos,mark⟩

theorem spent_append (j : EventId) (xs ys : List Payout) :
    spent j (xs ++ ys) = spent j xs + spent j ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append,spent,spent,Nat.add_assoc,ih]


theorem same_receipt (ok : evaluate i xs = .ok z) {s : Payout}
    (m : r ∈ z.posted) (n : s ∈ z.posted) (eq : r.settledBy = s.settledBy) :
    r.source = s.source := by
  have h := (graph.mp ok).run
  obtain ⟨_,u,v⟩ := witness ok m
  obtain ⟨_,w,b⟩ := witness ok n
  have first := last_mem v.full.allRows.last
  have second := last_mem b.full.allRows.last
  obtain ⟨me,_,_,_,tag⟩ := v.full.transfers h first
  obtain ⟨other,_,_,_,tag'⟩ := b.full.transfers h second
  rw [v.full.allRows.rows] at first
  have alone := unique_source h first me
  rw [v.last,b.last] at eq
  have same : w.closing = u.closing := by
    have inc : w.closing ∈ z.primary.events.filter (fun e => e.id == u.closing.id) :=
      List.mem_filter.mpr ⟨other,by simp [eq]⟩
    simpa [alone] using inc
  rw [same,tag] at tag'
  exact (Model.Recourse.mk.inj (List.cons.inj tag').1).2.1

private theorem bound_run {past rs : List Payout} {a : Answer}
    (h : Revision.evaluate i = .ok a) (j : EventId)
    (lim : spent j past ≤ received (payments i.story.rules a.events j .repeatRegress))
    (clear : checkRows (permit i.story.raw.terms i.story.rules a.events) past rs = none) :
    spent j (past ++ rs) ≤ received (payments i.story.rules a.events j .repeatRegress) := by
  induction rs generalizing past with
  | nil => simpa using lim
  | cons x rs ih =>
    rw [checkRows] at clear
    split at clear
    · contradiction
    next hv =>
      have step : spent j (past ++ [x]) ≤
          received (payments i.story.rules a.events j .repeatRegress) := by
        rw [spent_append,spent,spent,Nat.add_zero]
        split
        next src =>
          subst j
          obtain ⟨g,hg,_,_,_,bound⟩ := permit_iff.mp hv
          have full := full_of_filter h (fun e => before e x.event) (founded.mpr hg)
          rw [← full.allRows.rows, full.allRows.total]
          exact bound
        next ne => simpa using lim
      simpa [List.append_assoc] using ih step clear

theorem bound (ok : evaluate i xs = .ok z) (j : EventId) :
    spent j z.posted ≤ received (payments i.story.rules z.primary.events j .repeatRegress) := by
  have v := graph.mp ok
  have clear := v.paid
  rw [v.terms,v.rules] at clear
  exact bound_run (past := []) v.run j (Nat.zero_le _) clear



theorem shared_limit (ok : evaluate i xs = .ok z) (j : EventId) :
    received (payments i.story.rules z.primary.events j .refund) + spent j z.posted ≤
      (z.primary.accounts j).paid ∧
    (z.primary.accounts j).paid ≤ z.primary.principal.book.cost j .excess := by
  have h := (graph.mp ok).run
  refine ⟨?_,no_overpayment h j⟩
  cases eq : payments i.story.rules z.primary.events j .repeatRegress with
  | nil =>
    have le := bound ok j
    rw [eq,received] at le
    rw [Nat.eq_zero_of_le_zero le,Nat.add_zero]
    exact (amounts h j .refund).1
  | cons x es =>
    have m : x ∈ payments i.story.rules z.primary.events j .repeatRegress := by
      rw [eq]; exact .head _
    rw [no_competitor h (payment_source h m).1,received,Nat.zero_add]
    exact Nat.le_trans (bound ok j) (amounts h j .repeatRegress).1

theorem balances (ok : evaluate i xs = .ok z)
    (basis : (z.balance j).basis = .ok g) :
    Full i z.primary j g ∧ (z.balance j).dueToSurety = some 0 ∧
      (z.balance j).toSurety = g.receipts ∧
      ∃ n, (z.balance j).dueToDebtor = some n ∧ (z.balance j).returned + n = g.face := by
  have v := graph.mp ok
  change ground z.terms z.rules z.primary.events j = .ok g at basis
  rw [v.terms,v.rules] at basis
  have full := full_of_ground v.run basis
  have lim := bound ok j
  rw [← full.allRows.rows,full.allRows.total] at lim
  refine ⟨full,?_,?_,g.face - spent j z.posted,?_,?_⟩
  · simp [Report.balance,full.satisfied,regress,Claim.due]
  · simpa only [Report.balance,v.rules] using full.allRows.rows.symm
  · simp only [Report.balance,v.terms,v.rules,basis]; rfl
  · exact Nat.add_sub_of_le lim



theorem no_more (ok : evaluate i xs = .ok z)
    (zero : (z.balance r.source).dueToDebtor = some 0)
    (visible : r.day ≤ i.story.raw.asOf) (ys : List Payout) (w : Report) :
    evaluate i (xs ++ r :: ys) ≠ .ok w := by
  intro extra
  have v := graph.mp ok
  have u := graph.mp extra
  have cut : w.posted = z.posted ++ r :: observed i.story.raw.asOf ys := by
    simp [u.rows,v.rows,observed,filter_append,visible]
  obtain ⟨g,h⟩ := provenance extra cut
  have basis : (z.balance r.source).basis = .ok g := by
    change ground z.terms z.rules z.primary.events r.source = .ok g
    rw [v.terms,v.rules,Except.ok.inj (v.run.symm.trans u.run)]
    exact founded.mpr h.full.allRows
  obtain ⟨_,_,_,n,due,bal⟩ := balances ok basis
  rw [Option.some.inj (due.symm.trans zero),Nat.add_zero] at bal
  change spent r.source z.posted = g.face at bal
  have bound := h.bound
  rw [← bal] at bound
  exact Nat.not_lt.mpr bound (Nat.lt_add_of_pos_right h.positive)

end Revision.DerivedReturn
