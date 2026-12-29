import Dogma.CurrencyGap




set_option autoImplicit false
namespace Dogma.Currency.Fraction

def rubles (basis rate : Scale) : Scale :=
  ⟨basis.numerator * rate.numerator,basis.denominator * rate.denominator⟩

def value (i : Interpretation) (u : Unit) (paid : Nat) (n : Scale) (l a : Clause) (t : Table) := do
  let k ← fixing i u paid l a
  let s ← t k
  if 0 < n.denominator ∧ 0 < s.numerator ∧ 0 < s.denominator then
    some (k,s,rubles n s)
  else none

def Priced (i : Interpretation) (u : Unit) (paid : Nat) (n : Scale) (l a : Clause)
    (t : Table) (k : Fixing) (s q : Scale) :=
  Consistent i u paid l a k ∧ t k = some s ∧ 0 < n.denominator ∧
    0 < s.numerator ∧ 0 < s.denominator ∧
    q.numerator = n.numerator * s.numerator ∧ q.denominator = n.denominator * s.denominator

theorem value_iff (i u paid n l a t k s q) :
    value i u paid n l a t = some (k,s,q) ↔ Priced i u paid n l a t k s q := by
  simp only [value,Priced,← fixing_iff,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨x,h,y,g,p⟩
    split at p
    · rename_i a
      cases p
      exact ⟨h,g,a.1,a.2.1,a.2.2,rfl,rfl⟩
    · cases p
  · rintro ⟨h,g,d,x,y,r,e⟩
    refine ⟨k,h,s,g,?_⟩
    cases q
    simp_all [rubles]

def units (q : Scale) (perRuble : Nat) :=
  if 0 < perRuble then q.exact perRuble else none

theorem units_iff (q p x) :
    units q p = some x ↔ 0 < p ∧ 0 < q.denominator ∧ x*q.denominator = p*q.numerator := by
  by_cases ok : 0 < p <;> simp [units,ok,Scale.exact_iff]

theorem same_quote (i u day n l a t k s x) :
    quote i u day n l a t = some (k,s,x) ↔
    ∃ q, value i u day ⟨n,1⟩ l a t = some (k,s,q) ∧ units q 1 = some x := by
  rw [quote_iff]
  simp only [value_iff,Priced,units_iff,Exchange,Nat.one_mul]
  constructor
  · rintro ⟨h,g,p,d,e⟩
    exact ⟨⟨n*s.numerator,s.denominator⟩,⟨h,g,by decide,p,d,rfl,rfl⟩,by decide,d,e⟩
  · rintro ⟨q,⟨h,g,_,p,d,nq,dq⟩,_,_,e⟩
    rw [dq,nq] at e
    exact ⟨h,g,p,d,e⟩

theorem finer (q p x factor) (h : units q p = some x) (positive : 0 < factor) :
    units q (p*factor) = some (x*factor) := by
  obtain ⟨a,b,c⟩ := (units_iff ..).mp h
  refine (units_iff ..).mpr ⟨Nat.mul_pos a positive,b,?_⟩
  rw [Nat.mul_right_comm,c,Nat.mul_right_comm]

end Dogma.Currency.Fraction
