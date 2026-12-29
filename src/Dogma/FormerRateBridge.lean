import Dogma.FormerRateChain




set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate

theorem resolved (f n x stop b) (ok : Valid f n x) (p : Choice f stop x b) :
    Chain.regular f.file n (x.erase b) = true ∧
    assents x.change f.cut f.known (Chain.letters f.file (x.erase b)) = b := by
  cases b with
  | false =>
    exact ⟨((Bool.and_eq_true ..).mp ((valid_iff ..).mpr ok)).1,rfl⟩
  | true =>
    rcases p with ⟨_,h⟩ | ⟨w, hw, ⟨timely,_⟩ | ⟨_,h⟩⟩
    · cases h
    · obtain ⟨link, key, price, r, c⟩ := ok.2.2.2.2.2 w hw
      obtain ⟨i,j,k,l,u,_⟩ := ok
      simp [Chain.regular, Chain.document, Loan.file, Update.erase, Update.change,
        Price.terms, hw, link, key, price, r, c, i, j, k, l, positive, u,
        Chain.letters, assents, timely.1, timely.2.1]
    · cases h

theorem erase_step (f n s x stop b) (ok : Valid f n x) (p : Choice f stop x b) :
    Chain.step .whole f.file s.erase (x.erase b) = (step f s x b).erase := by
  have a := (resolved _ _ _ _ _ ok p).2
  have d : ¬ f.cut < x.change.day := Nat.not_lt.mpr ok.2.2.1
  change terms .whole s.prior x.change f.file.advance
    (Chain.letters f.file (x.erase b)) f.cut f.known = _
  unfold terms
  rw [if_neg d, a]
  unfold step
  cases b <;> cases stays s.prior x.change f.file.advance <;> rfl


inductive Projection (f : Loan) : Nat → List Update → List Chain.Edit → Prop
  | empty (n) : Projection f n [] []
  | add {n x xs b es} : Valid f n x → Choice f (endOf f xs) x b →
      Projection f x.version.day xs es → Projection f n (x::xs) (x.erase b::es)

theorem same_keys (f n xs es) (p : Projection f n xs es) :
    es.map (fun e => e.proposal.key) = keys xs := by
  induction p with
  | empty => rfl
  | add _ _ _ ih => rw [List.map, ih]; rfl

theorem project (f n s xs t) (h : History f n s xs t) :
    ∃ es, Projection f n xs es ∧ Chain.walk .whole f.file n s.erase es = some t.erase := by
  induction h with
  | done => exact ⟨[],.empty _,rfl⟩
  | @more n s x xs b z t v p r _ ih =>
    obtain ⟨es, path, w⟩ := ih
    refine ⟨_, .add v p path, ?_⟩
    rw [Chain.walk, if_pos (resolved _ _ _ _ _ v p).1, erase_step _ _ _ _ _ _ v p,
      (step_iff ..).mpr r]
    exact w

theorem lift (f n xs es) (p : Projection f n xs es) (s : Position) :
    ∃ t, History f n s xs t ∧ Chain.walk .whole f.file n s.erase es = some t.erase := by
  induction p generalizing s with
  | empty => exact ⟨s,.done _ _,rfl⟩
  | @add n x xs b es v p _ ih =>
    obtain ⟨t,path,w⟩ := ih (step f s x b)
    refine ⟨t,.more v p ((step_iff ..).mp rfl) path, ?_⟩
    rw [Chain.walk, if_pos (resolved _ _ _ _ _ v p).1, erase_step _ _ _ _ _ _ v p]
    exact w



theorem erase_iff (f xs z) :
    (∃ t ∈ run f xs, t.erase = z) ↔
    f.first.key ∉ keys (active f xs) ∧
      ∃ es, Projection f f.first.day (active f xs) es ∧
        Chain.run .whole f.file es = some z := by
  constructor
  · rintro ⟨t,h,rfl⟩
    obtain ⟨i,k,r⟩ := (run_iff ..).mp h
    obtain ⟨es,p,w⟩ := project _ _ _ _ _ r
    cases k with
    | add u ks =>
      refine ⟨u,es,p,(Chain.admitted ..).mpr ⟨(opening_iff ..).mpr i,?_,(Chain.chain ..).mp w⟩⟩
      rw [same_keys _ _ _ _ p]
      exact ks
  rintro ⟨u,es,p,w⟩
  obtain ⟨i,k,r⟩ := (Chain.admitted ..).mp w
  rw [same_keys _ _ _ _ p] at k
  obtain ⟨t,h,y⟩ := lift _ _ _ _ p (start f)
  refine ⟨t,(run_iff ..).mpr ⟨(opening_iff ..).mp i,.add u k,h⟩,?_⟩
  exact Option.some.inj (y.symm.trans ((Chain.chain ..).mpr r))



def Silent (f : Loan) : List Update → Prop
  | [] => True
  | x::xs => ¬ Choice f (endOf f xs) x true ∧ Silent f xs

theorem no_letters (f xs) (no : ∀ x ∈ xs, x.letter = none) : Silent f xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨by simp [Choice, no x (List.mem_cons_self ..)],
      ih (fun y m => no y (List.mem_cons_of_mem _ m))⟩

theorem silent_projection (f n xs es) (p : Projection f n xs es)
    (no : Silent f xs) : ∀ e ∈ es, Chain.silent f.file e := by
  induction p with
  | empty => simp
  | @add n x xs b es v c _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | m
    · have u : b = false := by
        cases b
        · rfl
        exact (no.1 c).elim
      exact (resolved _ _ _ _ _ v c).2.trans u
    exact ih no.2 e m

theorem no_increase (f xs a) (h : a ∈ assess f xs) (blank : f.advance = {})
    (no : Silent f (active f xs)) :
    a.position.room ≤ f.first.price.total ∧ a.payable ≤ (start f).payable f := by
  obtain ⟨⟨_,_,r⟩,m,c,_⟩ := (assess_iff ..).mp h
  obtain ⟨es,p,w⟩ := project _ _ _ _ _ r
  have u : f.file.advance = {} := by simp [Loan.file,blank]
  have l : a.position.room ≤ f.first.price.total :=
    Chain.earlier _ _ _ _ _ _ ((Chain.chain ..).mp w) u (silent_projection _ _ _ _ p no)
  exact ⟨l,by simp only [Position.payable,start]; omega⟩


theorem cap_independent (f : Loan) (xs : List Update) (m : Nat) :
    run {f with cap := m} xs = run f xs := by
  have e (n s ys) : walk {f with cap := m} n s ys = walk f n s ys := by
    induction ys generalizing n s with
    | nil => rfl
    | cons x ys ih =>
      rw [walk,walk]
      simp only [ih]
      rfl
  simp only [run]
  rw [e]
  rfl



theorem lost_price (f s x) (blank : f.advance = {})
    (harm : x.otherHarm = true) (same : x.version.price.total = s.room)
    (due : x.version.price.due = s.basis.price.due)
    (diff : x.version.price ≠ s.basis.price) :
    (step f s x false).erase = (step f s x true).erase ∧
    (step f s x false).basis.price ≠ (step f s x true).basis.price := by
  have bad : Adverse s x := .inr (.inr harm)
  obtain ⟨d,r,m,_⟩ := (former_terms f s x false _ blank rfl bad).mp rfl
  have yes : step f s x true = ⟨x.version,x.version,x.version.price.total,.specific⟩ := rfl
  simp only [Position.erase, Position.prior, d, r, m, yes, Price.terms,
    same, due, Nat.min_self]
  exact ⟨trivial,Ne.symm diff⟩


theorem basis_day (f n s xs t) (h : History f n s xs t)
    (prior : s.basis.day ≤ n) (activeDays : n ≤ f.cut) : t.basis.day ≤ f.cut := by
  induction h with
  | done => exact Nat.le_trans prior activeDays
  | more v _ r _ ih =>
    apply ih _ v.2.2.1
    rcases r.2 with ⟨_,e,_⟩ | ⟨_,_,_,e,_⟩
    · rw [e]
      exact Nat.le_refl _
    rw [e]
    exact Nat.le_trans prior (Nat.le_of_lt v.2.1)



theorem basis_iff (f n s x b) (v : Valid f n x) (prior : s.basis.day ≤ n)
    (blank : f.advance = {}) :
    (step f s x b).basis = s.basis ↔ b = false ∧ Adverse s x := by
  rw [← former_iff _ _ _ _ blank]
  have diff : x.version ≠ s.basis := by
    intro eq
    exact Nat.not_le_of_lt v.2.1 (eq.symm ▸ prior)
  unfold step
  cases b <;> cases stays s.prior x.change f.file.advance <;> simp [diff]


theorem survives (f s x) (blank : f.advance = {}) (bad : Adverse s x) :
    Chain.contrast s.erase (x.erase false) = ((step f s x false).erase, none) := by
  have g : Chain.growth s.erase (x.erase false) = true := by
    simpa [Chain.growth, Position.erase, Position.prior, Update.erase, Update.change,
      Price.terms, or_assoc] using bad
  obtain ⟨d,r,m,_⟩ := (former_terms f s x false _ blank rfl bad).mp rfl
  rw [Chain.keep _ _ g]
  simp only [Position.erase, Position.prior, d, r, m]
  rfl

end Dogma.Personal.Amend.FormerRate
