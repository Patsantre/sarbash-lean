import Dogma.GuaranteeCostAudit
import Dogma.GuaranteeCopies



set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.Inside
open Guarantee.Ledger (Payment)
structure Grant where
  permit : Permit
  demand : Key
  named : Person
  asset : Asset
  amount : Nat
  whenPaid : Moment
  effective : Evidence

def same (e : Item Payment) (a : Grant) :=
  a.demand==e.what.call && a.named==e.what.beneficiary && a.asset==e.what.asset &&
    a.amount==e.what.units && a.whenPaid==e.time && a.effective==.yes

def names (e : Item Payment) (xs : List Grant) :=
  (xs.filter (same e)).map Grant.permit
def permits (g : Undertaking) (e : Item Payment) (k : TypeOfPayment) (t : Moment)
    (s : Source) (xs : List Grant) := allowance g e k t s (names e xs)

def Covers (g : Undertaking) (e : Item Payment) (k : TypeOfPayment) (t : Moment)
    (s : Source) (n : Nat) (a : Grant) :=
  a.demand=e.what.call ∧ a.named=e.what.beneficiary ∧ a.asset=e.what.asset ∧ a.amount=e.what.units ∧
  a.whenPaid=e.time ∧ a.effective=.yes ∧ a.permit.instrument=g.id ∧
  a.permit.guarantor=g.parties.guarantor ∧ a.permit.principal=g.parties.principal ∧
  a.permit.payment=e.uid ∧ a.permit.reason=k ∧ a.permit.given.through t=true ∧
  (a.permit.source=.approval ∨ a.permit.given.through e.time=true) ∧
  a.permit.source=s ∧ n≤a.permit.amount

theorem permits_iff (g e k t s xs n) (hn : 0<n) :
    n≤permits g e k t s xs ↔ ∃ a ∈ xs, Covers g e k t s n a := by
  unfold permits
  rw [upTo _ _ _ _ _ _ _ hn]
  have m (a : Grant) : Covers g e k t s n a ↔
      same e a=true ∧ attaches g e k t a.permit=true ∧ a.permit.source=s ∧ n≤a.permit.amount := by
    simp [Covers,same,attaches_iff,and_assoc]
  simp only [m,names,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨p,⟨z,⟨i,h⟩,rfl⟩,q⟩
    exact ⟨z,i,h,q⟩
  · rintro ⟨z,i,h,q⟩
    exact ⟨z.permit,⟨z,⟨i,h⟩,rfl⟩,q⟩

def part (g : Undertaking) (e : Item Payment) (k : TypeOfPayment) (t : Moment)
    (scope : ExceptionScope) (xs : List Grant) :=
  let c := permits g e k t .agreement xs
  let a := if k=.sanction ∧ scope=.separate then 0 else permits g e k t .approval xs
  min e.what.units (max c a)

theorem part_iff (g e k t scope xs n) (h : 0<n) :
    n≤part g e k t scope xs ↔ n≤e.what.units ∧
    ((∃ a ∈ xs,Covers g e k t .agreement n a) ∨
      ((k=.performance ∨ scope=.common) ∧ ∃ a ∈ xs,Covers g e k t .approval n a)) := by
  rw [←permits_iff _ _ _ _ _ _ _ h,←permits_iff _ _ _ _ _ _ _ h]
  cases k <;> cases scope <;> simp [part] <;> omega

theorem atMost (g e k t scope xs) : part g e k t scope xs ≤ e.what.units :=
  Nat.min_le_left _ _

theorem split (g e t scope xs) :
    part g e .performance t scope xs =
      (divide true e.what.units 0 (permits g e .performance t .agreement xs)
        (permits g e .performance t .approval xs)).all := by
  simp [part,divide,Parts.all];omega

end Dogma.Guarantee.Recourse.Inside
