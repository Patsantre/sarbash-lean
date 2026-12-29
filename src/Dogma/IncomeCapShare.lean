import Dogma.IncomeCapChange
set_option autoImplicit false
namespace Dogma.IncomeCap.Share




inductive Round where | down | up
  deriving Repr, DecidableEq
structure Clause where
  part : Nat
  total : Nat
  byUnit : Round
  deriving Repr, DecidableEq

def Valid (c : Clause) := 0<c.part ∧ c.part≤c.total
instance (c : Clause) : Decidable (Valid c) := by unfold Valid; infer_instance

def units (c : Clause) (u : Nat) :=
  match c.byUnit with
  | .down => u*c.part / c.total
  | .up => (u*c.part+c.total-1)/c.total

def Rounded (c : Clause) (u n : Nat) : Prop :=
  match c.byUnit with
  | .down => n*c.total≤u*c.part ∧ u*c.part < n*c.total+c.total
  | .up => u*c.part≤n*c.total ∧ n*c.total < u*c.part+c.total

private theorem quotient (x b n : Nat) (pos : 0<b) :
    x/b=n ↔ n*b ≤ x ∧ x<n*b+b := by
  rw [←Nat.succ_mul]
  exact ⟨fun e => ⟨(Nat.le_div_iff_mul_le pos).mp (by omega),
    (Nat.div_lt_iff_lt_mul pos).mp (by omega)⟩,fun ⟨a,c⟩ => Nat.div_eq_of_lt_le a c⟩

theorem units_iff {c : Clause} (h : Valid c) (u n) : units c u=n ↔ Rounded c u n := by
  have p := Nat.lt_of_lt_of_le h.1 h.2
  have nn : 0 ≤ u*c.part := Nat.zero_le _
  cases a : c.byUnit <;> simp only [units,Rounded,a,quotient _ _ _ p]
  omega

theorem upper {c : Clause} (h : Valid c) (u : Nat) : units c u ≤ u := by
  have hp := Nat.lt_of_lt_of_le h.1 h.2
  have hu := Nat.mul_le_mul_left u h.2
  have law := (units_iff h u _).mp rfl
  apply Nat.le_of_not_lt
  intro hbad
  have x := Nat.mul_le_mul_right c.total (show u.succ≤units c u from hbad)
  rw [Nat.succ_mul] at x
  cases a : c.byUnit <;> simp only [Rounded,a] at law <;> omega

theorem whole {c : Clause} (h : Valid c) (eq : c.part=c.total) (u : Nat) :
    units c u=u := by
  have hp := Nat.lt_of_lt_of_le h.1 h.2
  rw [units_iff h]
  cases a : c.byUnit <;> simp only [Rounded,a,eq] <;> omega

theorem both (a b u : Nat) (g : 0<a ∧ a≤b) :
    units ⟨a,b,.down⟩ u=units ⟨a,b,.up⟩ u ↔ b ∣ u*a := by
  have d : Valid ⟨a,b,.down⟩ := g
  have p : Valid ⟨a,b,.up⟩ := g
  constructor
  · intro eq
    have f := (units_iff d u _).mp rfl
    have h := (units_iff p u _).mp eq.symm
    simp only [Rounded] at f h
    exact ⟨units ⟨a,b,.down⟩ u,by rw [Nat.mul_comm b];exact Nat.le_antisymm h.1 f.1⟩
  · rintro ⟨k,e⟩
    have eq : u*a=k*b := e.trans (Nat.mul_comm b k)
    have left : units ⟨a,b,.down⟩ u=k := by
      rw [units_iff d]
      simp only [Rounded]
      omega
    rw [left,eq_comm,units_iff p]
    simp only [Rounded]
    omega

end Dogma.IncomeCap.Share
