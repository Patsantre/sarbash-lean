import Dogma.DefencePriorityPlea




set_option autoImplicit false
namespace Dogma.DefencePriority
open Personal Personal.Promise Personal.Plea Personal.Plea.Bargain
open Secondary.Means (Reading)

theorem newAddress {f v q m} (e : Eligible f v q)
    (moved : occurred f q.demand.time = some m) :
    ∃ w, q.prior = some w ∧ w.letters.request.what.debtor = m.what.incoming ∧
      m.time.through w.letters.request.time = true ∧
      w.letters.request.time.earlier q.demand.time = true ∧
      w.letters.request.what.key = (money f.sale).key ∧
      w.letters.request.deal = (money f.sale).deal := by
  obtain ⟨_,_,_,_,_,_,_,_,u,w,_,_,_,k,l⟩ := e
  have start := l.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨a,b,_,c,_,_,_,h,_⟩ := (Secondary.addressed_iff ..).mp l.2.1.2.1
  simp only [relation,moved] at start a b c
  exact ⟨w,k,c.symm,start,h,b,a⟩

theorem oldAddress {f v q} (e : Eligible f v q)
    (prior : occurred f q.demand.time = none) :
    ∃ w, q.prior = some w ∧ w.letters.request.what.debtor = (money f.sale).debtor := by
  obtain ⟨_,_,_,_,_,_,_,_,u,w,_,_,_,k,l⟩ := e
  have c := ((Secondary.addressed_iff ..).mp l.2.1.2.1).2.2.2.1
  simp only [relation,prior] at c
  exact ⟨w,k,c.symm⟩



theorem formerCounter {f : Case} {d : Demand} {m : Item Change}
    (moved : occurred f d.time = some m) (keep : Retained f d.time)
    (u : Suit) (w : Record) (p : Offset.Claim) (held : p.b.creditor = (money f.sale).debtor)
    (same : w.counter = some p) :
    offset (relation f d.time u) (due f) w d = 0 := by
  obtain ⟨_,body,diff,_⟩ := keep m moved
  rw [body] at diff
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨z,k,g,_⟩ := (offset_iff _ _ _ _ 1 (by decide)).mp h
  have eq := Option.some.inj (same.symm.trans k)
  subst z
  have recip := g.2.2.2.2.1
  simp only [relation,moved,draft] at recip
  exact diff (recip.trans held)



theorem portfolio {f v q m} (e : Eligible f v q)
    (moved : occurred f q.demand.time = some m) (b : Bond)
    (sep : (money f.sale).key ≠ b.key) (held : b.creditor = (money f.sale).debtor)
    (toK : b.debtor = (money f.sale).creditor) :
    let a := money f.sale
    let after := Cession.replace a .debtor m.what.incoming
    Cession.Content a after ∧ Cession.portfolio [a,b] a .debtor m.what.incoming = some [after,b] ∧
    Assumption.Defence.reciprocal a b = true ∧ Assumption.Defence.reciprocal after b = false := by
  obtain ⟨_,_,_,_,retain,_,_,_,u,_,within,_,_,_,l⟩ := e
  obtain ⟨_,body,diff,_⟩ := retain m moved
  rw [body] at diff
  have ne := l.2.1.1.1
  have pos := l.2.1.1.2.2.2.2.1
  simp only [relation,moved] at ne pos
  obtain ⟨fo,_,_,_,_,_,_,_,_,deb,cr,_⟩ := within
  have old : (money f.sale).debtor ≠ (money f.sale).creditor := by
    intro eq
    exact fo.2.2.1 (cr.symm.trans (eq.symm.trans deb))
  obtain ⟨a₁,a₂,a₃,a₄,_⟩ :=
    Assumption.Defence.substitution _ _ _ sep held toK diff old ne pos
  exact ⟨a₁,a₂,a₃,a₄⟩




theorem sameLimit {f : Case} {v : Reading} {q₀ q₁ : Filing} {m : Item Change}
    (before : occurred f q₀.demand.time = none) (after : occurred f q₁.demand.time = some m)
    (e₀ : Eligible f v q₀) (e₁ : Eligible f v q₁)
    (doc : Unrestricted f q₀)
    (stable : delivered (atDate f q₀.demand.time) = delivered (atDate f q₁.demand.time)) :
    (∃ w, q₀.prior = some w ∧ w.letters.request.what.debtor = (money f.sale).debtor) ∧
    (∃ w, q₁.prior = some w ∧ w.letters.request.what.debtor = m.what.incoming) ∧
    protection (atDate f q₀.demand.time) = protection (atDate f q₁.demand.time) ∧
    ∀ j, j ≠ .personal → ∀ n s₀ s₁,
      (∃ r, answer f v q₀ j s₀ n = some r) ↔ (∃ r, answer f v q₁ j s₁ n = some r) := by
  obtain ⟨w,h,k,_⟩ := newAddress e₁ after
  have doc' : Unrestricted f q₁ := by
    unfold Unrestricted at doc ⊢
    cases page : f.document <;> rw [page] at doc <;> exact doc
  have lim : protection (atDate f q₀.demand.time) = protection (atDate f q₁.demand.time) := by
    rw [reduced _ e₀.1,reduced _ e₁.1]
    unfold earned
    rw [stable]
    rfl
  refine ⟨oldAddress e₀ before,⟨w,h,k⟩,lim,?_⟩
  intro j ok n s₀ s₁
  simp [plain_iff f v q₀ j s₀ n _ doc ok,plain_iff f v q₁ j s₁ n _ doc' ok,e₀,e₁,lim]

end Dogma.DefencePriority
