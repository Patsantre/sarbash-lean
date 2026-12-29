import Dogma.ForfeitLedger



set_option autoImplicit false
namespace Dogma.Forfeit.Period
structure Calendar where
  length : Nat → Nat
  positive : ∀ n, 0<length n
def day : Calendar := ⟨fun _ => 1,fun _ => Nat.succ_pos _⟩
def week : Calendar := ⟨fun _ => 7,fun _ => Nat.succ_pos _⟩
def edge (c : Calendar) : Nat → Nat
  | 0 => 0
  | k+1 => edge c k+c.length k
theorem growing (c i j) (h : i<j) : edge c i<edge c j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have p := c.positive j
    rw [edge]
    by_cases g : i=j
    · subst i; omega
    · have a := ih (by omega)
      omega

def completed (c : Calendar) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := completed c n
    if edge c (k+1)≤n+1 then k+1 else k
theorem interval (c n) :
    edge c (completed c n)≤n ∧ n<edge c (completed c n+1) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,by simpa [completed,edge] using c.positive 0⟩
  | succ n ih =>
    have u := growing c (completed c n+1) (completed c n+1+1) (by omega)
    simp only [completed]
    split <;> omega

theorem exactNumber (c n k) : completed c n=k ↔ edge c k≤n ∧ n<edge c (k+1) := by
  constructor
  · rintro rfl; exact interval c n
  · intro u
    have d := interval c n
    by_cases h : completed c n<k
    · have g : edge c (completed c n+1)≤edge c k := by
        by_cases e : completed c n+1=k
        · simp only [e,Nat.le_refl]
        · exact Nat.le_of_lt (growing c _ _ (by omega))
      omega
    by_cases h' : k<completed c n
    · have g : edge c (k+1)≤edge c (completed c n) := by
        by_cases e : k+1=completed c n
        · simp only [e,Nat.le_refl]
        · exact Nat.le_of_lt (growing c _ _ (by omega))
      omega
    omega

inductive Use where | complete | started deriving DecidableEq, Repr
def count (v : Use) (c : Calendar) (n : Nat) :=
  let k := completed c n
  if v==.started && decide (edge c k<n) then k+1 else k
def Charged (v : Use) (c : Calendar) (n k : Nat) :=
  ∃ i, edge c i≤n ∧ n<edge c (i+1) ∧
    k=(if v=.started ∧ edge c i<n then i+1 else i)
theorem earned (v c n k) : count v c n=k ↔ Charged v c n k := by
  unfold Charged
  constructor
  · rintro rfl
    exact ⟨_,(interval c n).1,(interval c n).2,by simp [count]⟩
  · rintro ⟨i,d,e,rfl⟩
    simp [count,(exactNumber ..).mpr ⟨d,e⟩]
theorem atEdge (v c k) : count v c (edge c k)=k := by
  have h := (exactNumber c (edge c k) k).mpr ⟨Nat.le_refl _,growing _ _ _ (by omega)⟩
  simp [count,h]
theorem different (c n) :
    count .complete c n≠count .started c n ↔ edge c (completed c n)<n := by
  simp [count]; split <;> omega
theorem monotone (v c n m) (h : n≤m) : count v c n≤count v c m := by
  have a := interval c n
  have b := interval c m
  have k : completed c n≤completed c m := by
    apply Nat.le_of_not_gt
    intro e
    by_cases eq : completed c n=completed c m+1
    · rw [eq] at a; omega
    have q := growing c (completed c m+1) (completed c n) (by omega)
    omega
  by_cases eq : completed c n=completed c m
  · simp only [count,eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    by_cases f : v=.started ∧ edge c (completed c m)<n
    · rw [if_pos f,if_pos ⟨f.1,Nat.lt_of_lt_of_le f.2 h⟩]
      exact Nat.le_refl _
    · rw [if_neg f]
      split <;> omega
  · simp only [count]
    split <;> split <;> omega
theorem oneDay (v n) : count v day n=n := by
  have e : edge day n=n := by
    induction n with
    | zero => rfl
    | succ n h => rw [edge,h]; rfl
  exact (congrArg (count v day) e.symm).trans (atEdge ..)
end Dogma.Forfeit.Period
