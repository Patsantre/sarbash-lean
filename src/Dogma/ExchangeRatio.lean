import Dogma.Quotation




set_option autoImplicit false
namespace Dogma.ExchangeTime.Ratio

inductive Terms where
  | unknown
  | uniform
  | agreed (rate : Scale)

  | split (firstCash firstGoods : Nat)
  deriving Repr, DecidableEq

def Terms.back : Terms → Terms
  | .agreed r => .agreed ⟨r.denominator,r.numerator⟩
  | .split a b => .split b a
  | u => u

def valid (v : Terms) (p q : Nat) :=
  decide (0 < p ∧ 0 < q) &&
  match v with
  | .unknown => false
  | .uniform => true
  | .agreed r => decide (0 < r.numerator) && r.exact p == some q
  | .split a b => decide (0 < a ∧ a < p ∧ 0 < b ∧ b < q)

def Allocation (v : Terms) (p q : Nat) : Prop :=
  0 < p ∧ 0 < q ∧
  match v with
  | .unknown => False
  | .uniform => True
  | .agreed r => 0 < r.numerator ∧ 0 < r.denominator ∧ q*r.denominator = p*r.numerator
  | .split a b => 0 < a ∧ a < p ∧ 0 < b ∧ b < q

theorem valid_iff (v p q) : valid v p q = true ↔ Allocation v p q := by
  cases v <;> simp [valid,Allocation,Scale.exact_iff,and_assoc]

theorem reverse_iff (v : Terms) (p q : Nat) :
    Allocation v.back q p ↔ Allocation v p q := by
  cases v <;> simp [Terms.back,Allocation,eq_comm,and_assoc,and_left_comm,and_comm]

theorem noSubstitution (p q r s) (a : Allocation (.agreed r) p q)
    (b : Allocation (.agreed s) p q) :
    r.numerator*s.denominator = s.numerator*r.denominator := by
  obtain ⟨pos,_,_,_,h⟩ := a
  obtain ⟨_,_,_,_,g⟩ := b
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [← Nat.mul_assoc,← h,Nat.mul_right_comm, g,Nat.mul_assoc]


def den (v : Terms) (p : Nat) :=
  match v with
  | .unknown => 0
  | .split a _ => a*(p-a)
  | _ => p


def weight (v : Terms) (p q x : Nat) :=
  match v with
  | .unknown => 0
  | .split a b => min x a * b * (p-a) + (x-a) * (q-b) * a
  | _ => x*q

theorem positive (v p q) (h : Allocation v p q) : 0 < den v p := by
  cases v with
  | unknown => exact False.elim h.2.2
  | split a b => exact Nat.mul_pos h.2.2.1 (Nat.sub_pos_of_lt h.2.2.2.1)
  | _ => exact h.1

theorem fromZero (v p q) : weight v p q 0 = 0 := by
  cases v <;> simp [weight]

theorem monotone (v p q x y) (h : x ≤ y) : weight v p q x ≤ weight v p q y := by
  cases v with
  | unknown => exact Nat.le_refl 0
  | split a b =>
    exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show min x a ≤ min y a by omega)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h a)))
  | _ => exact Nat.mul_le_mul_right _ h

theorem atSplit (a b p q) : weight (.split a b) p q a = b * den (.split a b) p := by
  simp [weight,den,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem face (v p q) (h : Allocation v p q) : weight v p q p = q * den v p := by
  cases v with
  | unknown => exact False.elim h.2.2
  | split a b =>
    obtain ⟨_,_,_,ha,_,hb⟩ := h
    have hx : a*b*(p-a) = b*(a*(p-a)) := by rw [Nat.mul_comm a b,Nat.mul_assoc]
    have hy : (p-a)*(q-b)*a = (q-b)*(a*(p-a)) := by
      rw [Nat.mul_comm (p-a),Nat.mul_assoc,Nat.mul_comm (p-a)]
    simp only [weight,den,Nat.min_eq_right (Nat.le_of_lt ha),hx,hy,← Nat.add_mul,
      Nat.add_sub_of_le (Nat.le_of_lt hb)]
  | _ => exact Nat.mul_comm _ _


theorem agreedRate (p q r x) (h : Allocation (.agreed r) p q) :
    weight (.agreed r) p q x * r.denominator =
      x*r.numerator * den (.agreed r) p := by
  change x*q*r.denominator = x*r.numerator*p
  rw [Nat.mul_assoc,h.2.2.2.2,Nat.mul_assoc,Nat.mul_comm p]



def band (v : Terms) (p q d m k : Nat) : Scale :=
  ⟨weight v p q d - max (weight v p q m) (k * den v p), den v p⟩

def fits (s : Scale) (n : Nat) :=
  decide (0 < n ∧ 0 < s.denominator ∧ n*s.denominator ≤ s.numerator)

theorem band_iff (v p q d m k n) (h : Allocation v p q) :
    fits (band v p q d m k) n = true ↔
      0 < n ∧ weight v p q m + n*den v p ≤ weight v p q d ∧
        (k+n)*den v p ≤ weight v p q d := by
  have pos := positive _ _ _ h
  simp only [fits,band,decide_eq_true_eq,pos,true_and,Nat.add_mul]
  by_cases a : 0 < n
  · have := Nat.mul_pos a pos
    omega
  · simp [a]

theorem full_iff (v p q m k n) (h : Allocation v p q) :
    fits (band v p q p m k) n = true ↔
      0 < n ∧ weight v p q m + n*den v p ≤ q*den v p ∧ k+n ≤ q := by
  rw [band_iff _ _ _ _ _ _ _ h,face _ _ _ h]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,Nat.mul_le_mul_right _⟩)
  intro a
  exact Nat.le_of_not_gt (fun g => Nat.not_lt_of_ge a (Nat.mul_lt_mul_of_pos_right g (positive _ _ _ h)))

theorem uniform_iff (p q m k n) (hp : 0 < p) (hq : 0 < q) :
    fits (band .uniform p q p m k) n = true ↔
      0 < n ∧ n*p ≤ (p-m)*q ∧ k+n ≤ q := by
  rw [full_iff _ _ _ _ _ _ ⟨hp,hq,trivial⟩]
  simp only [weight,den,Nat.mul_sub_right_distrib,Nat.mul_comm q p]
  by_cases a : 0 < n
  · have := Nat.mul_pos a hp
    omega
  · simp [a]

theorem inverse_iff (p q m k n) (hp : 0 < p) (hq : 0 < q) :
    fits (band Terms.uniform.back q p q k m) n = true ↔
      0 < n ∧ n*q ≤ (q-k)*p ∧ m+n ≤ p :=
  uniform_iff q p k m n hq hp

theorem splitBound (v p q d m k) (hd : d ≤ p) :
    (band v p q d m k).numerator + (band v p q p (max d m) k).numerator =
      (band v p q p m k).numerator := by
  have le := monotone v p q d p hd
  have e : weight v p q (max d m) = max (weight v p q d) (weight v p q m) := by
    rcases Nat.le_total d m with h|h
    · rw [Nat.max_eq_right h,Nat.max_eq_right (monotone _ _ _ _ _ h)]
    · rw [Nat.max_eq_left h,Nat.max_eq_left (monotone _ _ _ _ _ h)]
  simp only [band,e]
  omega

theorem integral_iff (v p q d m k n) (h : Allocation v p q) :
    (band v p q d m k).exact 1 = some n ↔
      n*den v p = weight v p q d - max (weight v p q m) (k*den v p) := by
  simp [Scale.exact_iff,band,positive _ _ _ h]

theorem residue (s : Scale) (h : 0 < s.denominator) :
    s.numerator / s.denominator * s.denominator + s.numerator % s.denominator = s.numerator ∧
    s.numerator % s.denominator < s.denominator ∧
    (s.exact 1 = none ↔ s.numerator % s.denominator ≠ 0) ∧
    ∀ n, fits s n = true ↔ 0 < n ∧ n ≤ s.numerator / s.denominator := by
  refine ⟨?_,Nat.mod_lt _ h,?_,?_⟩
  · rw [Nat.mul_comm,Nat.div_add_mod]
  · simp [Scale.exact,h]
  · intro n
    simp [fits,h,Nat.le_div_iff_mul_le h]

theorem cancelScale (x y z : Nat) (pos : 0 < z) : x*z ≤ y*z ↔ x ≤ y :=
  ⟨fun l => Nat.le_of_not_gt (fun o => Nat.not_lt_of_ge l
    (Nat.mul_lt_mul_of_pos_right o pos)),Nat.mul_le_mul_right z⟩



theorem inverse (v p q m k) (h : Allocation v p q) :
    k * den v p ≤ weight v p q m ↔ weight v.back q p k ≤ m * den v.back q := by
  cases v with
  | uniform | agreed => rfl
  | unknown => exact False.elim h.2.2
  | split a b =>
    have l := positive _ _ _ h
    have r := positive _ _ _ ((reverse_iff ..).mpr h)
    obtain ⟨_,_,ap,ha,bp,hb⟩ := h
    have pa := Nat.sub_pos_of_lt ha
    have qb := Nat.sub_pos_of_lt hb
    have first (x a b p q : Nat) (g : x < a) :
        weight (.split a b) p q x = x*b*(p-a) := by
      simp [weight,Nat.min_eq_left (Nat.le_of_lt g),Nat.sub_eq_zero_of_le (Nat.le_of_lt g)]
    have later (x a b p q : Nat) (g : a ≤ x) :
        weight (.split a b) p q x = b*den (.split a b) p + (x-a)*(q-b)*a := by
      simp [weight,den,Nat.min_eq_right g,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    have decompose (x y a p : Nat) (t : y ≤ x) :
        x*(a*(p-a)) = y*(a*(p-a)) + (x-y)*(p-a)*a := by
      rw [Nat.mul_assoc (x-y),Nat.mul_comm (p-a) a,← Nat.add_mul,Nat.add_sub_of_le t]
    simp only [Terms.back] at r ⊢
    by_cases g : m < a
    · rw [first _ _ _ _ _ g]
      by_cases j : k < b
      · rw [first _ _ _ _ _ j]
        simp only [den,← Nat.mul_assoc,cancelScale _ _ _ pa,cancelScale _ _ _ qb]
      · have j' := Nat.le_of_not_lt j
        have s := Nat.mul_le_mul_right (den (.split a b) p) j'
        have t := Nat.mul_lt_mul_of_pos_right g r
        have u : m*b*(p-a) < b*den (.split a b) p := by
          simp only [den,← Nat.mul_assoc]
          rw [Nat.mul_comm b a]
          exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right g bp) pa
        rw [later _ _ _ _ _ j']
        exact ⟨fun h => False.elim (Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le u s)),
          fun h => False.elim (Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le t (Nat.le_add_right ..)))⟩
    · have g' := Nat.le_of_not_lt g
      rw [later _ _ _ _ _ g']
      by_cases j : k < b
      · have s := Nat.mul_lt_mul_of_pos_right j l
        have t := Nat.mul_le_mul_right (den (.split b a) q) g'
        have u := monotone (.split b a) q p k b (Nat.le_of_lt j)
        rw [atSplit] at u
        exact ⟨fun _ => Nat.le_trans u t,fun _ => Nat.le_trans (Nat.le_of_lt s) (Nat.le_add_right ..)⟩
      · have j' := Nat.le_of_not_lt j
        rw [later _ _ _ _ _ j']
        simp only [den]
        rw [decompose _ _ a p j',decompose _ _ b q g']
        have ca := cancelScale ((k-b)*(p-a)) ((m-a)*(q-b)) a ap
        have cb := cancelScale ((k-b)*(p-a)) ((m-a)*(q-b)) b bp
        omega

end Dogma.ExchangeTime.Ratio
