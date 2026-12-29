import Dogma.MixedPayment
import Dogma.AmountBridge

set_option autoImplicit false
namespace Dogma.Amount.MixedPayment
open Components


def strict (k : Order) : Scheme :=
  let r := fromRank k ⟨1,2,3,4⟩
  let pos : Nat → Position
    | 1 => .first
    | 2 => .second
    | 3 => .third
    | _ => .last
  ⟨pos r.costs, pos r.charge, pos r.capital, pos r.late⟩

theorem strict_pool (k s) : pool (strict k) s = toRank k s := by
  rcases k with ⟨a,b⟩
  cases a <;> cases b <;> simp [pool,tranche,partAt,strict,fromRank,toRank,
    arrange,slot,restore,inverse]

theorem strict_at (k s i) : atPos (toRank k s) ((strict k).place i) = value s i := by
  rcases k with ⟨a,b⟩
  cases a <;> cases b <;> cases i <;> rfl

theorem strict_iff (k s p x) : Shares (strict k) s p x ↔ Applied k s p x := by
  simp only [Shares,strict_pool,strict_at,Nat.mul_comm (value x _)]
  rw [← apply_iff,applyPayment,← ranked_iff]
  constructor
  · rintro ⟨_,e,_⟩
    rw [e,(exactOrder ..).1]
  · rintro rfl
    refine ⟨(capacity k s p).1, ?_, fun _ => True.intro⟩
    exact (exactOrder ..).2.symm

theorem strict_paid (k s p) : allocate (strict k) s p = some (applyPayment k s p) := by
  rw [allocate_iff,strict_iff,← apply_iff]

theorem strict_rest (k s p) :
    (allocate (strict k) s p).map (rest s) = some (remains k s p) := by
  rw [strict_paid]
  rfl

theorem fraction_bounds (k s p i) :
    let f := fraction k s p i
    0 < f.2 ∧ f.1 ≤ value s i * f.2 ∧ f.1 * base k s i = numerator k s p i * f.2 := by
  unfold fraction
  split
  · rename_i z
    simp [(empty_base z).2 p]
  · rename_i z
    exact ⟨Nat.pos_of_ne_zero z, Nat.mul_le_mul_left _ (budget_le ..), rfl⟩

theorem Shares.remainder {k s p x} (h : Shares k s p x) :
    add x (rest s x) = s ∧ Within (rest s x) s ∧
    (∀ i, 0 ≤ value (rest s x) i ∧ value x i + value (rest s x) i = value s i) ∧
    (rest s x).total = s.total - p ∧ x.total + (p - s.total) = p := by
  have a := h.1
  have b := h.total
  have c := subtract s x a
  refine ⟨?_,?_,?_,by omega,by omega⟩
  · cases s
    simp only [Within,add,rest,Parts.mk.injEq] at *
    omega
  · simp only [Within,rest]
    omega
  · intro i
    cases i <;> simp only [Within,rest,value] at * <;> omega



theorem aggregate {q : Revision.Integrated.Request} {r : Revision.Integrated.Policy}
    {z : Revision.Integrated.Report} (ok : Revision.Integrated.evaluate q r = .ok z)
    {k s p x} (h : Shares k s p x) (face : s.total = q.input.story.raw.terms.principal)
    (paid : p = z.answer.principal.book.cash + z.answer.principal.book.offset) :
    (rest s x).total = z.answer.principal.book.remaining := by
  rw [h.remainder.2.2.2.1,paid,← Bridge.total_compatible q r z ok {} s face,balance]



def start (x : Parts) : Line → Nat
  | .costs => 0
  | .charge => x.costs
  | .capital => x.costs + x.charge
  | .late => x.costs + x.charge + x.capital

def Assigned (x : Parts) (n : Nat) (i : Line) : Prop :=
  start x i ≤ n ∧ n < start x i + value x i

theorem no_double {x n i j} (a : Assigned x n i) (b : Assigned x n j) : i = j := by
  cases i <;> cases j <;> first | rfl | (simp only [Assigned,start,value] at a b; omega)

theorem assigned_iff (x n) : (∃ i, Assigned x n i) ↔ n < x.total := by
  constructor
  · rintro ⟨i,a⟩
    cases i <;> simp only [Assigned,start,value,Parts.total] at a ⊢ <;> omega
  · intro m
    have u : Assigned x n .costs ∨ Assigned x n .charge ∨
        Assigned x n .capital ∨ Assigned x n .late := by
      simp only [Assigned,start,value,Parts.total] at m ⊢
      omega
    rcases u with a|a|a|a <;> exact ⟨_,a⟩

theorem Shares.unit_iff {k s p x} (h : Shares k s p x) (n : Nat) :
    (∃ i, Assigned x n i ∧ ∀ j, Assigned x n j → j = i) ↔ n < min p s.total := by
  rw [← h.total,← assigned_iff]
  exact ⟨fun ⟨i,a,_⟩ => ⟨i,a⟩,fun ⟨i,a⟩ => ⟨i,a,fun _ b => no_double b a⟩⟩

theorem pool_add (k s x) : pool k (add s x) = add (pool k s) (pool k x) := by
  have aux (j r : Position) (m n : Nat) :
      partAt j r (m+n) = partAt j r m + partAt j r n := by
    unfold partAt
    split <;> simp
  apply byPosition
  intro j
  cases j <;> simp only [atPos,pool,tranche,add,aux] <;> omega

theorem pool_rest (k : Scheme) {s x} (h : Within x s) :
    pool k (rest s x) = rest (pool k s) (pool k x) := by
  have g : add x (rest s x) = s := by
    cases s
    simp only [add,rest,Within,Parts.mk.injEq] at h ⊢
    omega
  have eq := pool_add k x (rest s x)
  rw [g] at eq
  generalize pool k s = a, pool k x = b, pool k (rest s x) = c at eq ⊢
  rw [eq]
  cases c
  simp [rest,add]
  omega

theorem rest_value (s x i) : value (rest s x) i = value s i - value x i := by
  cases i <;> rfl

theorem rest_at (s x j) : atPos (rest s x) j = atPos s j - atPos x j := by
  cases j <;> rfl

theorem plus_value (x y i) : value (add x y) i = value x i + value y i := by
  cases i <;> rfl

theorem plus_at (x y j) : atPos (add x y) j = atPos x j + atPos y j := by
  cases j <;> rfl

theorem ratio_twice {x y a u v d : Nat} (one : x*d = a*u)
    (two : y*(d-u) = (a-x)*v) (cap : y ≤ d-u) (limit : v ≤ d-u) :
    (x+y)*d = a*(u+v) := by
  rw [Nat.add_mul,Nat.mul_add,one]
  by_cases z : d-u = 0
  · have hy : y = 0 := by omega
    have hv : v = 0 := by omega
    simp [hy,hv]
  have residual : (a-x)*d = a*(d-u) := by
    rw [Nat.mul_sub_right_distrib,Nat.mul_sub_left_distrib,one]
  apply congrArg (a*u + ·)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero z)
  rw [Nat.mul_right_comm y,two,Nat.mul_right_comm (a-x),residual,Nat.mul_right_comm a]



theorem Shares.combine {k s p q x y} (a : Shares k s p x) (b : Shares k (rest s x) q y) :
    Shares k s (p+q) (add x y) := by
  have after := pool_rest k a.1
  have bound : ∀ j, atPos (pool k y) j ≤ atPos (pool k s) j - atPos (pool k x) j := by
    intro j
    have lim := budget_le k (rest s x) q j
    rwa [b.budget,after,rest_at] at lim
  refine ⟨?_,?_,?_⟩
  · have u := a.1
    have v := b.1
    simp only [Within,add,rest] at u v ⊢
    omega
  · rw [← ranked_iff,pool_add]
    change applyPayment {} (pool k s) (p+q) = _
    rw [together]
    have u : applyPayment {} (pool k s) p = pool k x := a.budget
    unfold remains
    rw [u,← after]
    exact congrArg (add (pool k x)) b.budget
  · intro i
    have two := b.2.2 i
    have cap := Nat.le_trans ((within_iff ..).mp b.1 i) (member_le k (rest s x) i)
    rw [after,rest_at,rest_value] at two
    rw [after,rest_at] at cap
    rw [plus_value,pool_add,plus_at]
    exact ratio_twice (a.2.2 i) two cap (bound _)

theorem sequential {k s p q x y} (a : allocate k s p = some x)
    (b : allocate k (rest s x) q = some y) :
    allocate k s (p+q) = some (add x y) ∧ rest (rest s x) y = rest s (add x y) := by
  rw [allocate_iff] at a b ⊢
  exact ⟨a.combine b,by simp only [rest,add,Nat.sub_sub]⟩




theorem Shares.proportion {k s p x} (h : Shares k s p x) {i j : Line}
    (same : k.place i = k.place j) :
    value x i * value s j = value x j * value s i ∧
    value (rest s x) i * value s j = value (rest s x) j * value s i := by
  have eq : value x i * value s j = value x j * value s i := by
    by_cases z : base k s i = 0
    · have small := (within_iff ..).mp h.1 i
      have zero := (empty_base z).1
      have xi : value x i = 0 := by omega
      simp [xi,zero]
    have u := h.2.2 i
    have v := h.2.2 j
    rw [← same] at v
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero z)
    unfold base
    rw [Nat.mul_right_comm (value x i),u,Nat.mul_right_comm (value x j),v,
      Nat.mul_right_comm (value s i),Nat.mul_right_comm (value s j),Nat.mul_comm (value s i)]
  refine ⟨eq,?_⟩
  rw [rest_value,rest_value,Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib,
    eq,Nat.mul_comm (value s i)]



def residualFraction (k : Scheme) (s : Parts) (p : Nat) (i : Line) : Nat × Nat :=
  let f := fraction k s p i
  (value s i * f.2 - f.1,f.2)

theorem scaled_balance (k s p i) :
    let f := fraction k s p i
    let z := residualFraction k s p i
    0 < z.2 ∧ z.2 = f.2 ∧ f.1 + z.1 = value s i * f.2 := by
  have b := fraction_bounds k s p i
  exact ⟨b.1,rfl,Nat.add_sub_of_le b.2.1⟩

end Dogma.Amount.MixedPayment
