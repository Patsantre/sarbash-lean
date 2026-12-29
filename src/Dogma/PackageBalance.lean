import Dogma.PackageRecord
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio

def size (c : Contract) := c.supply.debt.units
def price (c : Contract) := c.cash.units
def scale (c : Contract) := den c.conversion (size c)
def dueFor (c : Contract) (q : Nat) := weight c.conversion (size c) (price c) q
def bought (c : Contract) (m : Nat) := weight c.conversion.back (price c) (size c) m
def countBy (c : Contract) := den c.conversion.back (price c)

def sums (c : Contract) (z : Totals) : Value :=
  ⟨⟨bought c z.paid,countBy c⟩,⟨dueFor c z.taken,scale c⟩,
    band c.conversion (size c) (price c) z.taken 0 z.paid,
    band c.conversion (size c) (price c) (size c) z.taken z.paid⟩

def unearned (c : Contract) (z : Totals) := price c * scale c - dueFor c z.taken
def balance (c : Contract) (z : Totals) := (price c-z.paid)*scale c

theorem allocated {c xs t z} (a : Journal c xs t z) :
    Allocation c.conversion (size c) (price c) := a.1.2.1

theorem denominators {c xs t z} (a : Journal c xs t z) :
    0<scale c ∧ 0<countBy c :=
  ⟨positive _ _ _ (allocated a),positive _ _ _ ((reverse_iff ..).mpr (allocated a))⟩

theorem bounded {c xs t z} (a : Journal c xs t z) :
    dueFor c z.taken≤price c*scale c ∧ z.paid*scale c≤price c*scale c ∧
    bought c z.paid≤size c*countBy c := by
  have u := allocated a
  obtain ⟨_,_,_,_,_,_,k,m⟩ := a
  have r := (reverse_iff ..).mpr u
  exact ⟨Nat.le_trans (monotone _ _ _ _ _ k) (Nat.le_of_eq (face _ _ _ u)),
    Nat.mul_le_mul_right _ m,
    Nat.le_trans (monotone _ _ _ _ _ m) (Nat.le_of_eq (face _ _ _ r))⟩

theorem value_iff {c xs t z} (a : Journal c xs t z) (b : Value) :
    sums c z=b ↔
    b.bought=⟨bought c z.paid,countBy c⟩ ∧
    b.acceptedPrice=⟨dueFor c z.taken,scale c⟩ ∧
    b.unpaidAccepted=⟨dueFor c z.taken-z.paid*scale c,scale c⟩ ∧
    b.missingPrice=⟨min (unearned c z) (balance c z),scale c⟩ := by
  have g : sums c z =
      ⟨⟨bought c z.paid,countBy c⟩,⟨dueFor c z.taken,scale c⟩,
        ⟨dueFor c z.taken-z.paid*scale c,scale c⟩,
        ⟨min (unearned c z) (balance c z),scale c⟩⟩ := by
    have q := face _ _ _ (allocated a)
    simp only [sums,band,dueFor,scale,unearned,balance,Nat.mul_sub_right_distrib,
      fromZero,q,Nat.zero_max,Value.mk.injEq,Scale.mk.injEq,true_and,and_true,and_self]
    omega
  rw [g]
  cases b
  simp only [Value.mk.injEq,and_assoc,eq_comm]

theorem divide {c xs t z} (a : Journal c xs t z) :
    let v := sums c z
    v.unpaidAccepted.numerator+v.missingPrice.numerator=balance c z ∧
    v.unpaidAccepted.denominator=scale c ∧ v.missingPrice.denominator=scale c ∧
    (v.unpaidAccepted.numerator=0 ↔ z.taken*countBy c ≤ bought c z.paid) := by
  obtain ⟨_,_,l,r⟩ := (value_iff a _).mp rfl
  have y : z.taken*countBy c ≤ bought c z.paid ↔ dueFor c z.taken ≤ z.paid*scale c := by
    have d := inverse _ _ _ z.paid z.taken ((reverse_iff ..).mpr (allocated a))
    have inv : c.conversion.back.back=c.conversion := by cases c.conversion <;> rfl
    rw [inv] at d
    exact d
  have x := (bounded a).1
  simp only [l,r,y, balance,Nat.mul_sub_right_distrib, unearned,true_and,and_true]
  omega

end Dogma.Exchange.Batch.Package
