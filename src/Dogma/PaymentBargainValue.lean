import Dogma.PaymentBargainReturn





set_option autoImplicit false
namespace Dogma.Reserve.PaymentBargain

structure Prices where
  reference : Nat
  agreed : Nat
  deriving Repr, DecidableEq



structure Concession where
  units : Nat
  perUnit : Option Nat
  deriving Repr, DecidableEq

structure Negotiation where
  prices : Option Prices

  comparable : Bool
  other : Option Concession

  cost : Option Nat

  additive : Bool
  deriving Repr, DecidableEq



def difference (b : Negotiation) : Option Int :=
  b.prices.map fun p => (p.reference : Int) - p.agreed

theorem difference_iff (b d) :
    difference b = some d ↔ ∃ p, b.prices = some p ∧ (p.reference : Int) = p.agreed + d := by
  simp only [difference,Option.map_eq_some']
  apply exists_congr
  intro p
  apply and_congr_right'
  omega

theorem price_change_iff (b) :
    (∃ d, difference b = some d ∧ d ≠ 0) ↔
    ∃ p, b.prices = some p ∧ p.reference ≠ p.agreed := by
  cases e : b.prices with
  | none => simp [difference,e]
  | some p => simp [difference,e]; omega

def otherValue (b : Negotiation) : Option Nat := do
  let c ← b.other
  if c.units = 0 then some 0 else c.perUnit.map (c.units * ·)

def Valued (b : Negotiation) (n : Nat) : Prop :=
  ∃ c, b.other = some c ∧ ((c.units = 0 ∧ n = 0) ∨
    (0 < c.units ∧ ∃ r, c.perUnit = some r ∧ n = c.units * r))

theorem other_iff (b n) : otherValue b = some n ↔ Valued b n := by
  cases e : b.other with
  | none => simp [otherValue,Valued,e]
  | some c =>
    by_cases h : c.units = 0
    · simp [otherValue,Valued,e,h,eq_comm]
    · have g := Nat.pos_of_ne_zero h
      simp [otherValue,Valued,e,h,g,Option.map_eq_some',eq_comm]

theorem unpriced_iff (b) :
    otherValue b = none ↔ b.other = none ∨
      ∃ c, b.other = some c ∧ 0 < c.units ∧ c.perUnit = none := by
  cases e : b.other with
  | none => simp [otherValue,e]
  | some c =>
    cases h : c.perUnit <;> by_cases g : c.units = 0 <;>
      simp [otherValue,e,h,g] <;> omega




def beforeFee (b : Negotiation) : Option Int := do
  if !b.comparable || !b.additive then none else
  let d ← difference b
  let n ← otherValue b
  let k ← b.cost
  return d + n - k

def Balance (b : Negotiation) (s : Int) : Prop :=
  b.comparable = true ∧ b.additive = true ∧
  ∃ p n k, b.prices = some p ∧ Valued b n ∧ b.cost = some k ∧
    (p.reference : Int) + n = p.agreed + (k : Int) + s

theorem before_iff (b s) : beforeFee b = some s ↔ Balance b s := by
  by_cases g : b.comparable = true ∧ b.additive = true
  · simp only [beforeFee,g.1,g.2,Bool.not_true,Bool.or_self, Bool.false_eq_true,
      if_false,bind,pure,Option.some.injEq,Option.bind_eq_some,difference_iff,other_iff,Balance,true_and]
    constructor
    · rintro ⟨d,⟨p,a,u⟩,n,v,k,w,e⟩
      change d + (n : Int) - k = s at e
      exact ⟨p,n,k,a,v,w,by omega⟩
    · rintro ⟨p,n,k,a,v,w,e⟩
      refine ⟨(p.reference : Int) - p.agreed,⟨p,a,by omega⟩,n,v,k,w,?_⟩
      change (p.reference : Int) - p.agreed + n - k = s
      omega
  · cases u : b.comparable <;> cases v : b.additive <;>
      simp [u,v,beforeFee,Balance] at g ⊢

def afterFee (b : Negotiation) (fee : Option Nat) : Option Int := do
  let s ← beforeFee b
  let f ← fee
  return s + f

theorem after_iff (b fee s) :
    afterFee b fee = some s ↔ ∃ f, fee = some f ∧ Balance b (s - f) := by
  simp only [afterFee,bind,pure,Option.some.injEq,Option.bind_eq_some,← before_iff]
  constructor
  · rintro ⟨z,v,f,w,e⟩
    change z + (f : Int) = s at e
    exact ⟨f,w,by rw [show s - (f : Int) = z by omega]; exact v⟩
  · rintro ⟨f,w,v⟩
    refine ⟨_,v,f,w,?_⟩
    change s - (f : Int) + f = s
    omega




theorem no_cap (b : Negotiation) (u : Nat) (pos : 0 < u)
    (h : b.other = some ⟨u,none⟩) :
    otherValue b = none ∧ (∀ fee, afterFee b fee = none) ∧
    ∀ cap : Nat, ∃ rate n, otherValue {b with other:=some ⟨u,some rate⟩} = some n ∧ cap < n := by
  have v := (unpriced_iff b).mpr (.inr ⟨_,h,pos,rfl⟩)
  refine ⟨v,?_,?_⟩
  · intro fee
    cases d : difference b <;> simp [afterFee,beforeFee,d,v]
  · intro cap
    refine ⟨cap+1,u*(cap+1),(other_iff ..).mpr ⟨_,rfl,.inr ⟨pos,_,rfl,rfl⟩⟩,?_⟩
    have k := Nat.mul_le_mul_right (cap+1) pos
    simpa using k

end Dogma.Reserve.PaymentBargain
