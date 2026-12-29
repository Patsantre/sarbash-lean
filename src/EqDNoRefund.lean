import EqDBase
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
set_option maxHeartbeats 500000

theorem refundShape {b : Book} {i : Nat} {c : Claim}
    (ok : Ledger.review b i (some .refund) = .ok c) :
    ∃ l, b.lookup i = some l ∧ 0 < l.excess ∧ l.bearer = some c.holder ∧
      c.debtor = b.terms.creditor ∧ c.limit = l.excess := by
  simp only [Ledger.review,pure,Except.pure,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  · rename_i l look
    split at ok
    · rename_i holder owns
      have result : ∀ d m, entitlement b.terms b l .refund = .ok (d,m) →
          0 < l.excess ∧ d = b.terms.creditor ∧ m = l.excess := by
        intro d m got
        simp only [entitlement,Path.pool,pure,Except.pure,bind,Except.bind,throw,throwThe,
          MonadExceptOf.throw,owns,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,↓reduceIte] at got
        repeat' first | contradiction | split at got
        cases Except.ok.inj got
        exact ⟨Nat.pos_of_ne_zero (by assumption),rfl,rfl⟩
      split at ok
      · contradiction
      rename_i v ent
      obtain ⟨d,m⟩ := v
      obtain ⟨pos,who,qty⟩ := result d m ent
      repeat' first | contradiction | split at ok
      cases Except.ok.inj ok
      exact ⟨l,look,pos,owns,who,qty⟩
    contradiction
  contradiction

theorem internalPath {h : History} {p : Rules} {b : Book} {e : Event} {payer i w : Nat}
    {q : Path} {why : String}
    (d : Model.internal h p b e payer = .reimburse i q w why) :
    ∃ c, Model.review h p b i q = .ok c := by
  unfold Model.internal at d
  split at d
  · split at d
    · contradiction
    cases d
    exact ⟨_,by assumption⟩
  · contradiction
  contradiction

theorem paidPath {h : History} {p : Rules} {b : Book} {e : Event} {payer payee whom n i w : Nat}
    {q : Path} {why : String} (shape : e.fact = .paid payer payee whom n)
    (d : qualify p h b e = .reimburse i q w why) :
    q ≠ .repeatRegress := by
  intro eq
  subst q
  simp only [qualify,shape] at d
  split at d
  · obtain ⟨c,good⟩ := internalPath d
    unfold Model.review at good
    split at good <;> simp [fits] at good
  repeat' first | contradiction | split at d
  unfold guarantor at d
  repeat' first | contradiction | split at d

theorem onlyCredit {t : Terms} {p : Rules} {b : Book} {e : Event}
    {i holder : Nat} {path : Path} {s : String}
    (terms : b.terms = t) (eligible : ∀ y w n, e.fact ≠ .paid t.creditor y w n)
    (flow : classify t (qualify p) b e = .ok (.reimbursement i path holder s)) :
    path.pool = .credited := by
  unfold classify at flow
  split at flow
  · rename_i payer payee whom n shape
    generalize h : qualify p (priorHistory t b e) b e = d at flow
    simp only [classifyPayment,bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw] at flow
    repeat' first | contradiction | split at flow
    simp only [Except.ok.injEq,Flow.reimbursement.injEq] at flow
    obtain ⟨rfl,rfl,rfl,rfl⟩ := flow
    have disabled := paidPath shape h
    rename_i c bound good persons
    cases path <;> first | rfl | contradiction | skip
    have eq := (refundShape good).choose_spec.2.2.2.1
    rw [terms] at eq
    have payerK : payer = t.creditor := by
      simp [eq] at persons
      exact persons.1.1.1
    exact False.elim (eligible payee whom n (by rw [shape,payerK]))
    cases Except.ok.inj flow
  · simp only [classifyOffset,bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw] at flow
    repeat' first | contradiction | split at flow
    cases Except.ok.inj flow
  cases Except.ok.inj flow

theorem unreturned {t : Terms} {p : Rules} {b v : Book} {es : List Event}
    (terms : b.terms = t) (eligible : ∀ e ∈ es, ∀ y w n, e.fact ≠ .paid t.creditor y w n)
    (ok : run t (qualify p) b es = .ok v) (id : Nat) :
    v.reimbursed id .excess = b.reimbursed id .excess := by
  induction es generalizing b with
  | nil => rw [run] at ok; cases Except.ok.inj ok; rfl
  | cons e es ih =>
    rw [run] at ok
    split at ok
    · contradiction
    rename_i mid first
    obtain ⟨_,f,h,_,rfl⟩ := step_ok first
    have tail : ∀ x ∈ es, ∀ y w n, x.fact ≠ .paid t.creditor y w n :=
      fun x mem => eligible x (List.mem_cons_of_mem _ mem)
    rw [ih (b := b.post e f) terms tail ok]
    have zero : (Line.mk e b.remaining f).reimbursed id .excess = 0 := by
      cases f <;> try rfl
      have pool := onlyCredit terms (eligible e (by simp)) h
      simp [Line.reimbursed,pool]
    simp only [Book.reimbursed,Book.post,total_append,total,zero,Nat.add_zero]

theorem excessNeverPaid {i : Input} {a : Answer} (ok : Model.evaluate i = .ok a) (id : Nat) :
    a.book.reimbursed id .excess = 0 := by
  have r := evaluate_run ((graph _ _).mp ok).money
  exact unreturned (t := a.h.terms) (p := a.rules) (b := .initial a.h.terms) (es := a.h.events)
    rfl (fun _ m y w n => noCreditor (toWho := y) (whom := w) (n := n) ok m) r id

theorem refundOnly {i : Input} {a : Answer} (ok : Model.evaluate i = .ok a)
    {id : Nat} {c : Claim} (reviewed : a.review id .refund = .ok c) :
    ∃ l, a.book.lookup id = some l ∧ 0 < l.excess ∧ l.bearer = some c.holder ∧
      c.debtor = a.h.terms.creditor ∧ c.limit = l.excess ∧ c.recovered = 0 ∧
      c.due = l.excess ∧ c.source = id ∧ c.path = .refund := by
  have r := (bare reviewed).1
  obtain ⟨l,h,n,w,d,q⟩ := refundShape r
  rw [fixed_terms ((graph _ _).mp ok).money] at d
  obtain ⟨src,path,rec,_,_⟩ := review_sound r
  have nothing := rec.trans (excessNeverPaid ok id)
  exact ⟨l,h,n,w,d,q,nothing,by simp [Claim.due,q,nothing],src,path⟩

theorem refundClosed {i : Input} {a : Answer} (ok : Model.evaluate i = .ok a)
    {id : Nat} {c : Claim} (reviewed : a.review id .refund = .ok c) :
    a.book.remaining = 0 ∧ c.due ≤ a.book.excess := by
  obtain ⟨l,lookup,positive,_,_,_,_,due,_⟩ := refundOnly ok reviewed
  have mem : l ∈ a.book.entries := by
    unfold Book.lookup at lookup
    generalize a.book.entries = rows at lookup ⊢
    induction rows with
    | nil => contradiction
    | cons y rows ih =>
      rw [List.find?] at lookup
      split at lookup
      · cases Option.some.inj lookup; exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ (ih lookup)
  obtain ⟨x,y,h⟩ := locate_line mem
  have le : l.excess ≤ a.book.excess := by
    simp only [Book.excess,h,total_append,total,Money]; omega
  exact ⟨(overpayment ((graph _ _).mp ok).money).2.1 (Nat.lt_of_lt_of_le positive le),by rw [due]; exact le⟩
end Compare.D
