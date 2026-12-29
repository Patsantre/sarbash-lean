import Dogma.InterestBill
import Dogma.Compound




set_option autoImplicit false
namespace Dogma.Interest.Bonds.Layer
open Components
structure Clause where
  original : Bond
  bill : Key
  agreed : Bool
  connected : Bool
  start : Moment
  stop : Moment
  factor : Scale
  deriving Repr, DecidableEq

def terms (p : Period) (t : Clause) : Compound.Contract :=
  ⟨false,bothInBusiness p.file.c,t.connected,t.agreed⟩

def Interval (p : Period) (t : Clause) (e : Item Delivery) :=
  t.original=p.file.c.bond ∧ t.bill=p.feeId ∧ t.original.basis=.agreement ∧
    e.time.earlier t.start=true ∧ t.start.earlier t.stop=true ∧
    0<t.factor.numerator ∧ 0<t.factor.denominator
instance (p t e) : Decidable (Interval p t e) := by unfold Interval;infer_instance

def Enabled (p : Period) (t : Clause) (e : Item Delivery) :=
  Interval p t e ∧ t.agreed=true ∧ business p.file.c.debtor=true ∧
    business p.file.c.creditor=true ∧ t.connected=true

def usable (p : Period) (t : Clause) (e : Item Delivery) :=
  decide (Interval p t e) && Compound.effect .contract (terms p t) == .exception

theorem usable_iff (p t e) : usable p t e=true ↔ Enabled p t e := by
  simp [usable,(Compound.effect_iff ..).1,Enabled,Compound.ExceptionToBar,
    terms,bothInBusiness,and_assoc]

def afterPayment (p : Period) (curve : Schedule) (e : Item Delivery) (t : Clause) := do
  let (z,y) ← pay p curve e
  if usable p t e then
    some (z,y,Scale.mk (y.charge*t.factor.numerator) t.factor.denominator)
  else none

def Posted (p : Period) (curve : Schedule) (e : Item Delivery) (z : Pair) (y : Parts) :=
  Due p curve z ∧ Separate p e ∧
    ∃ k x, Amount.Selected p.model.order p.file.c.bond p.file.agreement k ∧
      Amount.Applied k (allDue z) e.what.units x ∧ Amount.rest (allDue z) x = y

theorem posting (p curve e z y) : Posted p curve e z y ↔ pay p curve e=some (z,y) :=
  (pay_iff ..).symm

theorem second_iff (p curve e t z y q) :
    afterPayment p curve e t = some (z,y,q) ↔
    Posted p curve e z y ∧ Enabled p t e ∧
      q.numerator=y.charge*t.factor.numerator ∧ q.denominator=t.factor.denominator := by
  rw [posting,← usable_iff]
  cases h : pay p curve e with
  | none => simp [afterPayment,h]
  | some u =>
    obtain ⟨b,s⟩ := u
    cases q
    cases g : usable p t e <;> simp [afterPayment,h,g,Scale.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    · rintro ⟨⟨rfl,rfl⟩,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩

theorem residual (p curve e t z y q) (h : afterPayment p curve e t=some (z,y,q)) :
    0<q.denominator ∧ (0<q.numerator ↔ 0<y.charge) ∧
    q.numerator + (z.charge.units-y.charge)*t.factor.numerator =
      z.charge.units*t.factor.numerator := by
  obtain ⟨k,a,r,s⟩ := (second_iff ..).mp h
  obtain ⟨_,_,u,_⟩ := conserved _ _ _ _ _ ((posting ..).mp k)
  have v := a.1.2.2.2.2.2.1
  rw [r,s,← Nat.add_mul,Nat.add_sub_of_le u]
  exact ⟨a.1.2.2.2.2.2.2,⟨fun i => Nat.pos_of_mul_pos_right i,fun i => Nat.mul_pos i v⟩,rfl⟩

theorem same_base (p curve e t z y q) (h : afterPayment p curve e t=some (z,y,q)) :
    let m := Compound.shift y y.charge
    Compound.addition .contract (terms p t) true y y.charge=some m ∧
    m.total=y.total ∧ m.capital*t.factor.numerator=y.capital*t.factor.numerator+q.numerator ∧
    ∀ k, 0<k → Compound.addition .contract (terms p t) true m k=none := by
  obtain ⟨_,a,r,_⟩ := (second_iff ..).mp h
  have b := ((usable_iff ..).mpr a)
  simp only [usable,Bool.and_eq_true,beq_iff_eq] at b
  refine ⟨by simp [Compound.addition,b.2],Compound.conserve y y.charge (Nat.le_refl _),?_,?_⟩
  · simp [Compound.shift,Nat.add_mul,r]
  · intro k pos
    simp [Compound.addition,Compound.shift,Nat.ne_of_gt pos]
end Dogma.Interest.Bonds.Layer
