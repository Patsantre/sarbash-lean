import Dogma.Bilateral



set_option autoImplicit false
namespace Dogma.Bilateral

def CanAsk (d : Deal) (k m : Person) (r : Reading) (xs : List Link) (x : Link) : Prop :=
  x ∈ xs ∧ x.duty.deal = d ∧ (x.role = .main ∨ r = .allDuties) ∧
    x.duty.matches ⟨k,m,x.duty.conduct,x.duty.object,x.duty.units⟩ = true

theorem creditor_view (d : Deal) (m k : Person) (r : Reading) (xs : List Link) :
    Direction d m k r xs ↔ ∃ x, CanAsk d k m r xs x := by
  simp [Direction,CanAsk,demand_iff,Owes,and_assoc,and_left_comm,and_comm]

theorem two_positions (d : Deal) (p q : Person) (r : Reading) (xs : List Link) :
    twoSided d p q r xs = true ↔ p ≠ q ∧
      ∃ x y, x ≠ y ∧ CanAsk d q p r xs x ∧ CanAsk d p q r xs y := by
  rw [both_iff,creditor_view,creditor_view]
  constructor
  · rintro ⟨h,⟨x,a⟩,⟨y,b⟩⟩
    refine ⟨h,x,y,?_,a,b⟩
    rintro rfl
    exact h (((demand_iff _ _).mp a.2.2.2).1.symm.trans ((demand_iff _ _).mp b.2.2.2).1)
  · rintro ⟨h,x,y,_,a,b⟩
    exact ⟨h,⟨x,a⟩,⟨y,b⟩⟩

theorem exchanged_parties :
    twoSided 7 10 20 .allDuties (sale Sale.terms) = true ∧
    twoSided 7 10 20 .allDuties (gifts Sale.terms) = false ∧
    (Sale.transfer Sale.terms).matches ⟨20,10,.doAct,.thing 6,1⟩ = true ∧
    (Sale.transfer Sale.terms).matches ⟨10,20,.doAct,.thing 6,1⟩ = false ∧
    (Sale.fee Sale.terms).matches ⟨10,20,.doAct,.money 1,5⟩ = true ∧
    (Sale.fee Sale.terms).matches ⟨10,20,.doAct,.money 1,4⟩ = false := by decide

end Dogma.Bilateral
