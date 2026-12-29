import Dogma.InterestBonds



set_option autoImplicit false
namespace Dogma.Interest.Bonds
open Components

def allDue (z : Pair) : Parts := ⟨0,z.charge.units,z.capital.units,0⟩
def priority (p : Period) :=
  Amount.rank p.model.order p.file.c.bond p.file.agreement p.file.instruction

def laterPayment (p : Period) (e : Item Delivery) :=
  decide (p.last < e.time.day) && p.file.events.all (fun a => a.uid != e.uid) &&
    p.file.c.bond.direct e

def Separate (p : Period) (e : Item Delivery) :=
  p.last < e.time.day ∧ (∀ a ∈ p.file.events, a.uid ≠ e.uid) ∧ Qualifies p.file.c.bond e

theorem later_iff (p e) : laterPayment p e=true ↔ Separate p e := by
  simp [laterPayment,Separate,List.all_eq_true,direct_iff,and_assoc]

def pay (p : Period) (curve : Schedule) (e : Item Delivery) := do
  let z ← issue p curve
  if laterPayment p e then
    some (z,Amount.remains (priority p) (allDue z) e.what.units)
  else none

theorem pay_iff (p curve e z y) :
    pay p curve e = some (z,y) ↔
    Due p curve z ∧ Separate p e ∧
    ∃ k x, Amount.Selected p.model.order p.file.c.bond p.file.agreement k ∧
      Amount.Applied k (allDue z) e.what.units x ∧ Amount.rest (allDue z) x = y := by
  have order (k) : Amount.Selected p.model.order p.file.c.bond p.file.agreement k ↔
    priority p = k := (Amount.rank_iff ..).symm
  simp only [pay,bind,Option.bind_eq_some,← issue_iff,← later_iff,order,← Amount.apply_iff,
    exists_eq_left',Amount.remains]
  cases issue p curve <;> cases laterPayment p e <;> simp
  rintro rfl
  exact Iff.rfl

theorem conserved (p curve e z y) (ok : pay p curve e = some (z,y)) :
    y.costs = 0 ∧ y.late = 0 ∧ y.charge ≤ z.charge.units ∧ y.capital ≤ z.capital.units ∧
    (z.charge.units-y.charge)+(z.capital.units-y.capital)+
      (e.what.units-(z.charge.units+z.capital.units))=e.what.units ∧
    ∀ a ∈ p.file.events, a.uid ≠ e.uid ∧ a.time.earlier e.time = true := by
  obtain ⟨⟨_,_,_,_,_,_,_,cut,_⟩,⟨afterDay,disjoint,_⟩,k,x,_,⟨within,total,_⟩,rfl⟩ :=
    (pay_iff ..).mp ok
  have timing : ∀ a ∈ p.file.events, a.uid ≠ e.uid ∧ a.time.earlier e.time = true := by
    intro a u
    exact ⟨disjoint _ u,(Moment.before_iff ..).mpr (Or.inl (Nat.lt_of_le_of_lt (cut.2.2.2.2 _ u) afterDay))⟩
  simp only [allDue,Parts.total,Amount.Within,Amount.rest] at *
  exact ⟨by omega,by omega,by omega,by omega,by omega,timing⟩

end Dogma.Interest.Bonds
