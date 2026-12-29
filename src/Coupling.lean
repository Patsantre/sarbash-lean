import Proofs
set_option autoImplicit false
namespace Life.Model


theorem approvedPayment {h : History} {p : Rules} {b : Ledger.Book}
    {who holder : Person} {amount : Money} {s : String}
    (ok : guarantor h p b who amount = .cash holder s) :
    holder = h.terms.surety ∧ ∃ r x m, Surety.evaluate h (facts h p b false) = .ok r ∧
      side r who = some x ∧ x.cover.value = some true ∧ x.covered = some m ∧
      min amount b.remaining ≤ m := by
  unfold guarantor at ok
  split at ok
  · contradiction
  next r eval =>
    split at ok
    · next c x _ pos =>
      split at ok
      · next yes =>
        cases ok
        obtain ⟨cov,bound⟩ := Bool.and_eq_true _ _ |>.mp yes
        cases eq : x.covered with
        | none => simp [eq,Option.any] at bound
        | some m =>
          exact ⟨rfl,r,x,m,eval,pos,by simpa using cov,eq,by simpa [eq,Option.any] using bound⟩
      · contradiction
    · contradiction

theorem qualifySurety {h : History} {p : Rules} {b : Ledger.Book} {e : Event}
    {who holder : Person} {amount : Money} {s : String}
    (paid : e.fact = .paid h.terms.surety h.terms.creditor who amount)
    (ok : qualify p h b e = .cash holder s) :
    p.funds = .ownExpense ∧ (debt h p).debtor who = some true ∧
    guarantor h p b who amount = .cash holder s := by
  simp only [qualify,paid,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,beq_self_eq_true] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  next verified =>
    split at ok
    · contradiction
    next active => exact ⟨by simpa using verified,by simpa using active,ok⟩

theorem paidByP {i : Input} {a : Answer} (d : Derivation i a)
    {xs ys : List Event} {e : Event} {who : Person} {n : Money}
    (atRow : a.h.events = xs ++ e :: ys)
    (paid : e.fact = .paid a.h.terms.surety a.h.terms.creditor who n) :
    ∃ u r x m, Ledger.run a.h.terms (qualify a.rules) (.initial a.h.terms) xs = .ok u ∧
      u.events = xs ∧ (debt (prior a.h e) a.rules).debtor who = some true ∧
      Surety.evaluate (prior a.h e) (facts (prior a.h e) a.rules u false) = .ok r ∧
      side r who = some x ∧ x.cover.value = some true ∧ x.covered = some m ∧
      min n u.remaining ≤ m ∧ a.book.cost e.id .credited = min u.remaining n ∧
      a.book.cost e.id .excess = n - u.remaining := by
  obtain ⟨eq,_,_,u,v,run,hu,step,_⟩ := causal d atRow (by rw [paid]; simp)
  have ev : u.events = xs := (Ledger.run_sound (Ledger.initial_sound _) run).2
  obtain ⟨_,f,flow,_,_⟩ := Ledger.step_ok step
  have cash : ∃ holder reason, qualify a.rules (prior a.h e) u e = .cash holder reason := by
    simp only [Ledger.classify,paid,hu] at flow
    have ok : ∃ holder reason, qualify a.rules (prior a.h e) u e = .cash holder reason ∨
        qualify a.rules (prior a.h e) u e = .unknown reason := by
      have same : (prior a.h e).terms = a.h.terms := rfl
      simp only [qualify,paid,same,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
        beq_self_eq_true]
      unfold guarantor
      repeat' first | split | exact ⟨0,_,Or.inr rfl⟩ | exact ⟨_,_,Or.inl rfl⟩
    obtain ⟨holder,reason,hc | bad⟩ := ok
    · exact ⟨holder,reason,hc⟩
    · rw [bad] at flow
      simp only [Ledger.classifyPayment,bind,Except.bind,pure,Except.pure,throw,throwThe,
          MonadExceptOf.throw] at flow
      repeat' first | contradiction | split at flow
  obtain ⟨holder,s,hc⟩ := cash
  obtain ⟨_,role,c⟩ := qualifySurety (h := prior a.h e) paid hc
  obtain ⟨_,r,x,m,he,hs,hv,hm,le⟩ := approvedPayment c
  obtain ⟨w,hw,credit,over,_⟩ := Ledger.payment_once d.money atRow paid
    (holder := holder) (reason := s) (by
      intro w hw
      cases Except.ok.inj (run.symm.trans hw)
      rw [← eq]; exact hc)
  cases Except.ok.inj (run.symm.trans hw)
  exact ⟨u,r,x,m,run,ev,role,he,hs,hv,hm,le,credit,over⟩


def plain (t : Terms) (e : Event) : Prop :=
  match e.fact with
  | .paid payer payee _ _ => payer ≠ t.surety ∧ payee = t.creditor
  | _ => True

theorem independentStep (p : Rules) (r : Surety.Reading)
    (t : Terms) (u : Ledger.Book) (e : Event) (safe : plain t e) :
    Ledger.step t (qualify {p with reading := r}) u e = Ledger.step t (qualify p) u e := by
  have eq : Ledger.classify t (qualify {p with reading := r}) u e =
      Ledger.classify t (qualify p) u e := by
    cases he : e.fact <;> try (simp only [Ledger.classify,he]; done)
    case paid payer payee who n =>
      simp only [plain,he] at safe
      obtain ⟨ne,rfl⟩ := safe
      simp [Ledger.classify,he,qualify,Ledger.priorHistory,ne]
      <;> rfl
    case offsetApplied => simp only [Ledger.classify,he,qualify]; rfl
  unfold Ledger.step; rw [eq]

theorem independentBook (h : History) (p : Rules) (r : Surety.Reading)
    (safe : ∀ e ∈ h.events, plain h.terms e) :
    Ledger.evaluate h (ledger h {p with reading := r}) = Ledger.evaluate h (ledger h p) := by
  have runs (xs : List Event) (hyp : ∀ e ∈ xs, plain h.terms e) (b : Ledger.Book) :
      Ledger.run h.terms (qualify {p with reading := r}) b xs =
        Ledger.run h.terms (qualify p) b xs := by
    induction xs generalizing b with
    | nil => rfl
    | cons e es ih =>
      rw [Ledger.run,Ledger.run,independentStep _ _ _ _ _ (hyp _ (by simp))]
      split
      · rfl
      · exact ih (fun x hx => hyp x (by simp [hx])) _
  unfold Ledger.evaluate ledger
  simp only [runs h.events safe]

end Life.Model
