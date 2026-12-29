import Dogma.PriorityPact



set_option autoImplicit false
namespace Dogma.Amount.MixedPayment
open Components

theorem barrier (k : Order) :
    remains k awarded.parts 600 ≠ ⟨0,150,250,0⟩ := by
  rcases k with ⟨a,b⟩
  cases a <;> cases b <;> decide

inductive Line where
  | costs | charge | capital | late
  deriving DecidableEq, Repr

structure Scheme where
  costs : Position
  charge : Position
  capital : Position
  late : Position
  deriving DecidableEq, Repr

def Scheme.place (k : Scheme) : Line → Position
  | .costs => k.costs
  | .charge => k.charge
  | .capital => k.capital
  | .late => k.late

def value (s : Parts) : Line → Nat
  | .costs => s.costs
  | .charge => s.charge
  | .capital => s.capital
  | .late => s.late

def pack (f : Line → Nat) : Parts := ⟨f .costs, f .charge, f .capital, f .late⟩

@[simp] theorem value_pack (f i) : value (pack f) i = f i := by cases i <;> rfl

theorem byLine {x y : Parts} (h : ∀ i, value x i = value y i) : x = y := by
  cases x
  cases y
  exact Parts.mk.injEq .. |>.mpr ⟨h .costs, h .charge, h .capital, h .late⟩

theorem within_iff (x y) : Within x y ↔ ∀ i, value x i ≤ value y i := by
  constructor
  · rintro ⟨a,b,c,d⟩ i
    cases i
    exact a
    exact b
    exact c
    exact d
  · exact fun h => ⟨h .costs, h .charge, h .capital, h .late⟩

def atPos (s : Parts) : Position → Nat
  | .first => s.costs
  | .second => s.charge
  | .third => s.capital
  | .last => s.late

theorem byPosition {x y : Parts} (h : ∀ j, atPos x j = atPos y j) : x = y := by
  cases x
  cases y
  exact Parts.mk.injEq .. |>.mpr ⟨h .first, h .second, h .third, h .last⟩



def partAt (j r : Position) (n : Nat) : Nat := if r = j then n else 0

def tranche (k : Scheme) (s : Parts) (j : Position) :=
  partAt j k.costs s.costs + partAt j k.charge s.charge +
  partAt j k.capital s.capital + partAt j k.late s.late

def pool (k : Scheme) (s : Parts) : Parts :=
  ⟨tranche k s .first, tranche k s .second, tranche k s .third, tranche k s .last⟩

theorem pool_at (k s j) : atPos (pool k s) j = tranche k s j := by cases j <;> rfl

theorem pool_total (k : Scheme) (s : Parts) : (pool k s).total = s.total := by
  have once (j : Position) (n : Nat) :
      partAt .first j n + partAt .second j n + partAt .third j n + partAt .last j n = n := by
    cases j <;> simp [partAt]
  have a := once k.costs s.costs
  have b := once k.charge s.charge
  have c := once k.capital s.capital
  have d := once k.late s.late
  simp only [Parts.total,pool,tranche]
  omega

theorem member_le (k s i) : value s i ≤ atPos (pool k s) (k.place i) := by
  rw [pool_at]
  cases i <;> simp only [tranche,value,Scheme.place,partAt,if_true] <;> omega


def budgets (k : Scheme) (s : Parts) (p : Nat) := distribute (pool k s) p

theorem budget_le (k s p j) : atPos (budgets k s p) j ≤ atPos (pool k s) j := by
  obtain ⟨a,b,c,d,_⟩ := (ranked_iff (pool k s) p _).mp rfl
  cases j
  exact a
  exact b
  exact c
  exact d



def Shares (k : Scheme) (s : Parts) (p : Nat) (x : Parts) : Prop :=
  Within x s ∧ Ranked (pool k s) p (pool k x) ∧
  ∀ i, value x i * atPos (pool k s) (k.place i) =
       value s i * atPos (pool k x) (k.place i)

theorem Shares.budget {k s p x} (h : Shares k s p x) : budgets k s p = pool k x :=
  (ranked_iff ..).mpr h.2.1

theorem Shares.total {k s p x} (h : Shares k s p x) : x.total = min p s.total := by
  have m := h.2.1.2.2.2.2.1
  rwa [pool_total,pool_total] at m



theorem collect (k : Scheme) (s x b : Parts) (hx : Within x s)
    (hb : ∀ j, atPos b j ≤ atPos (pool k s) j)
    (ratio : ∀ i, value x i * atPos (pool k s) (k.place i) =
                  value s i * atPos b (k.place i)) :
    pool k x = b := by
  apply byPosition
  intro j
  have cut (i : Line) :
      partAt j (k.place i) (value x i) * atPos (pool k s) j =
      partAt j (k.place i) (value s i) * atPos b j := by
    by_cases a : k.place i = j
    · simpa [partAt,a] using ratio i
    · simp [partAt,a]
  have small (i : Line) :
      partAt j (k.place i) (value x i) ≤ partAt j (k.place i) (value s i) := by
    unfold partAt
    split
    · exact (within_iff ..).mp hx i
    · exact Nat.le_refl _
  by_cases z : atPos (pool k s) j = 0
  · have le := hb j
    have a := small .costs
    have c := small .charge
    have d := small .capital
    have e := small .late
    simp only [pool_at,tranche,Scheme.place,value] at *
    omega
  · apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero z)
    conv => rhs; rw [Nat.mul_comm]
    suffices tranche k x j * atPos (pool k s) j = tranche k s j * atPos b j by
      simpa only [pool_at] using this
    unfold tranche
    simp only [Nat.add_mul]
    have plus {a b c d : Nat} (u : a = b) (v : c = d) : a + c = b + d := by rw [u,v]
    exact plus (plus (plus (cut .costs) (cut .charge)) (cut .capital)) (cut .late)

def base (k : Scheme) (s : Parts) (i : Line) := atPos (pool k s) (k.place i)

def numerator (k : Scheme) (s : Parts) (p : Nat) (i : Line) :=
  value s i * atPos (budgets k s p) (k.place i)


def fraction (k : Scheme) (s : Parts) (p : Nat) (i : Line) : Nat × Nat :=
  if base k s i = 0 then (0,1) else (numerator k s p i, base k s i)

def integral (k : Scheme) (s : Parts) (p : Nat) : Bool :=
  let ok := fun i => decide (base k s i ∣ numerator k s p i)
  ok .costs && ok .charge && ok .capital && ok .late

theorem integral_iff (k s p) :
    integral k s p = true ↔ ∀ i, base k s i ∣ numerator k s p i := by
  simp only [integral,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩ i
    cases i
    exact a
    exact b
    exact c
    exact d
  · exact fun h => ⟨⟨⟨h .costs,h .charge⟩,h .capital⟩,h .late⟩

private def units (k : Scheme) (s : Parts) (p : Nat) (i : Line) : Nat :=
  if base k s i = 0 then 0 else numerator k s p i / base k s i


def allocate (k : Scheme) (s : Parts) (p : Nat) : Option Parts :=
  if integral k s p then some (pack (units k s p))
  else none

theorem empty_base {k s i} (h : base k s i = 0) :
    value s i = 0 ∧ ∀ p, numerator k s p i = 0 := by
  have u : value s i ≤ base k s i := member_le k s i
  have z : value s i = 0 := by omega
  exact ⟨z, fun p => by simp [numerator,z]⟩

theorem allocate_iff (k s p x) : allocate k s p = some x ↔ Shares k s p x := by
  constructor
  · unfold allocate
    split
    · rename_i ok
      intro h
      cases Option.some.inj h
      let a := pack (units k s p)
      have rat (i : Line) : value a i * base k s i = numerator k s p i := by
        rw [show value a i = _ from value_pack _ _]
        unfold units
        split
        · rename_i z
          simp [(empty_base z).2 p]
        · exact Nat.div_mul_cancel ((integral_iff ..).mp ok i)
      have cap : Within a s := by
        rw [within_iff]
        intro i
        by_cases z : base k s i = 0
        · simp [a,units,z]
        have t : value a i * base k s i ≤ value s i * base k s i :=
          (rat i) ▸ (Nat.mul_le_mul_left (value s i) (budget_le k s p (k.place i)))
        rw [Nat.mul_comm (value a i), Nat.mul_comm (value s i)] at t
        exact Nat.le_of_mul_le_mul_left t (Nat.pos_of_ne_zero z)
      have g := collect k s a (budgets k s p) cap (budget_le k s p) rat
      refine ⟨cap, (ranked_iff ..).mp g.symm, ?_⟩
      intro i
      change _ = _ * atPos (pool k a) _
      rw [g]
      exact rat i
    · intro h; cases h
  · intro h
    have rat (i : Line) : value x i * base k s i = numerator k s p i := by
      rw [numerator,h.budget]
      exact h.2.2 i
    have ok : integral k s p = true := by
      rw [integral_iff]
      intro i
      rw [← rat i]
      exact Nat.dvd_mul_left _ _
    rw [allocate,if_pos ok]
    apply congrArg some
    apply byLine
    intro i
    rw [value_pack,units,← rat i]
    by_cases z : base k s i = 0
    · have w := (within_iff ..).mp h.1 i
      rw [(empty_base z).1] at w
      simp [z,Nat.eq_zero_of_le_zero w]
    rw [if_neg z,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero z)]

theorem no_integer_iff (k s p) :
    allocate k s p = none ↔ ¬ ∃ x, Shares k s p x := by
  simp only [← allocate_iff]
  cases allocate k s p <;> simp

theorem fractional_iff (k s p) :
    allocate k s p = none ↔ ∃ i, 0 < base k s i ∧ ¬ base k s i ∣ numerator k s p i := by
  have test : allocate k s p = none ↔ ¬ integral k s p = true := by
    unfold allocate
    split <;> simp_all
  rw [test,integral_iff]
  constructor
  · intro h
    have fail : ∃ i, ¬ base k s i ∣ numerator k s p i := by
      by_cases a : base k s .costs ∣ numerator k s p .costs
      · by_cases b : base k s .charge ∣ numerator k s p .charge
        · by_cases c : base k s .capital ∣ numerator k s p .capital
          · refine ⟨.late,fun d => h ?_⟩
            intro i
            cases i
            exact a
            exact b
            exact c
            exact d
          · exact ⟨.capital,c⟩
        · exact ⟨.charge,b⟩
      · exact ⟨.costs,a⟩
    obtain ⟨i,u⟩ := fail
    refine ⟨i,Nat.pos_of_ne_zero ?_,u⟩
    intro z
    apply u
    rw [(empty_base z).2 p]
    exact Nat.dvd_zero _
  · rintro ⟨i,_,bad⟩ h
    exact bad (h i)

theorem Shares.unique {k s p x y} (h : Shares k s p x) (g : Shares k s p y) : x = y :=
  Option.some.inj (((allocate_iff ..).mpr h).symm.trans ((allocate_iff ..).mpr g))

end Dogma.Amount.MixedPayment
