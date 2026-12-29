import Sarbash
set_option autoImplicit false
namespace Revision
open Life Life.Ledger Mixed

variable {a : Life.Model.Answer} {d : Evidence} {p : Life.Model.Rules}
         {b z : Accounts} {id : EventId}


structure Safe (a : Life.Model.Answer) (b z : Accounts) : Prop where
  limit : ∀ j, (z j).paid ≤ capacity a j
  monotone : ∀ j, (b j).paid ≤ (z j).paid
  locked : ∀ j q, (b j).chosen = some q → (z j).chosen = some q

theorem step_safe {r : Payment} (limit : ∀ j, (b j).paid ≤ capacity a j)
    (ok : applyPayment a b r = .ok z) : Safe a b z := by
  unfold applyPayment at ok
  split at ok
  · contradiction
  next w step =>
    obtain ⟨_,allowed,bound,eq⟩ := post_exact.mp step
    cases Except.ok.inj ok
    subst w
    constructor
    · intro j
      by_cases h : j = r.source
      · subst j
        simpa using Nat.le_trans bound (Nat.min_le_right _ _)
      · simpa [h] using limit j
    · intro j
      by_cases h : j = r.source
      · subst j
        simp [Nat.le_add_right]
      · simp [h]
    · intro j q chosen
      by_cases h : j = r.source
      · subst j
        simp [chosen] at allowed
        simp [allowed]
      · simp [h,chosen]



theorem settle_safe {rows : List Event} (limit : ∀ j, (b j).paid ≤ capacity a j)
    (ok : settle a d p b rows = .ok z) : Safe a b z := by
  induction rows generalizing b with
  | nil =>
    simp only [settle,Except.ok.injEq] at ok
    subst z
    exact ⟨limit, fun _ => Nat.le_refl _, fun _ _ h => h⟩
  | cons e es ih =>
    simp only [settle] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    next new pay =>
      have head := step_safe limit pay
      have tail := ih head.limit ok
      exact ⟨tail.limit, fun j => Nat.le_trans (head.monotone j) (tail.monotone j),
        fun j q h => tail.locked j q (head.locked j q h)⟩

variable {i : Input} {y : Answer}

theorem accepted (run : evaluate i = .ok y) :
    Life.Model.evaluate (principalInput i.story) = .ok y.principal ∧
    Notice.check (principalInput i.story) i.offsets = .ok () ∧
    settle y.principal i.evidence i.story.rules (fun _ => {}) (returns i) = .ok y.accounts ∧
    y.events = visible i.story.raw ∧ y.evidence = i.evidence := by
  unfold evaluate at run
  split at run
  · contradiction
  dsimp only at run
  split at run
  · contradiction
  next a ha =>
    split at run
    · contradiction
    next hn =>
      split at run
      · contradiction
      next b hb =>
        cases Except.ok.inj run
        exact ⟨ha,hn,hb,rfl,rfl⟩

theorem no_overpayment (run : evaluate i = .ok y) (j : EventId) :
    (y.accounts j).paid ≤ y.principal.book.cost j .excess :=
  (settle_safe (b := fun _ => {}) (a := y.principal) (fun _ => Nat.zero_le _) (accepted run).2.2.1).limit j

theorem offset_bound (run : evaluate i = .ok y) {xs ys : List Event}
    (cut : visible (principalInput i.story).raw = xs ++ ys)
    {key : Nat} {s : B.Statement} (doc : i.offsets.statements key = some s) :
    Notice.spent i.offsets key xs ≤ s.declared :=
  Notice.statementLimit (accepted run).2.1 cut doc

theorem title_bound (run : evaluate i = .ok y) {xs ys : List Event}
    (cut : visible (principalInput i.story).raw = xs ++ ys)
    {key : Nat} {t : B.Title} (doc : i.offsets.titles key = some t) :
    B.used i.offsets.papers key xs ≤ t.face :=
  Notice.titleLimit (accepted run).2.1 cut doc

theorem posted (run : evaluate i = .ok y) {xs ys : List Event} {e : Event} {w n : Nat}
    (cut : visible (principalInput i.story).raw = xs ++ e :: ys)
    (fact : e.fact = .offsetApplied w n) :
    ∃ k s, Notice.Valid (principalInput i.story) i.offsets xs e w n k s ∧
      y.principal.book.cost e.id .credited = n ∧ y.principal.book.cost e.id .excess = 0 ∧
      ∃ why, why ≠ "" ∧ y.principal.book.lookup e.id = some
        ⟨e,(Compare.B.totals i.story.raw.terms xs).left,.offset w s.byWhom why⟩ :=
  Notice.booked (accepted run).1 (accepted run).2.1 cut fact

theorem reason_kept (c : Claim) (s : E.Status) (choice : Option Path)
    (day : Day) (term : Option (E.Dated E.Term)) (h : s ≠ .supported) :
    result c s choice day term = .conditional c s := by
  simp [result,h]

theorem distinct_causes (c : Claim) (choice : Option Path) (day : Day)
    (term : Option (E.Dated E.Term)) :
    result c .unknown choice day term ≠ result c .excluded choice day term := by
  rw [reason_kept _ _ _ _ _ (by decide),reason_kept _ _ _ _ _ (by decide)]
  simp

theorem title_requires_choice {q : Path} (pool : q.pool = .excess)
    {c : Claim} {stage : E.Enforcement} (h : y.review id q = .title c stage) :
    y.choice id = some q := by
  simp only [Answer.review,pool] at h
  cases hc : y.choice id with
  | none =>
    simp [hc,Option.any,result] at h
    repeat' first | contradiction | split at h
  | some p =>
    by_cases eq : p = q
    · exact congrArg some eq
    simp [hc,Option.any,eq] at h
    repeat' first | contradiction | split at h

theorem exclusive {c k : Claim} {s t : E.Enforcement}
    (one : y.review id .refund = .title c s) (two : y.review id .repeatRegress = .title k t) :
    False := by
  have h := (title_requires_choice (q := .refund) rfl one).symm.trans (title_requires_choice (q := .repeatRegress) rfl two)
  contradiction

end Revision
