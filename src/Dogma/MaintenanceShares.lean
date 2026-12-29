import Dogma.MaintenanceIndex
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Maintenance.Ordinary



structure Portion where
  amount : Nat
  parts : Nat
  deriving Repr, DecidableEq

def portion (z : Facts) : Portion := ⟨z.bond.units*z.newIndex,z.oldIndex⟩
def Portion.integer (a : Portion) := a.amount / a.parts
def Portion.remaining (a : Portion) := a.amount % a.parts

theorem division (z : Facts) (a : Assured z) :
    let q := portion z
    q.integer*q.parts+q.remaining=q.amount ∧ q.remaining<q.parts ∧
    q.integer*q.parts≤q.amount ∧ q.amount<(q.integer+1)*q.parts := by
  have pos := a.2.2.2.1
  have e := Nat.div_add_mod (z.bond.units*z.newIndex) z.oldIndex
  rw [Nat.mul_comm z.oldIndex] at e
  have k := Nat.mod_lt (z.bond.units*z.newIndex) pos
  simp only [portion,Portion.integer,Portion.remaining,Nat.succ_mul]
  generalize z.bond.units*z.newIndex / z.oldIndex = whole at e ⊢
  generalize z.bond.units*z.newIndex % z.oldIndex = left at e k ⊢
  omega

theorem exactUnits (z : Facts) (a : Assured z) (growth : z.oldIndex<z.newIndex) (x : Nat) :
    calculate {} z=.increased x ↔
    (portion z).integer=x ∧ (portion z).remaining=0 := by
  rw [up]
  have pos := a.2.2.2.1
  have e := (division z a).1
  constructor
  · rintro ⟨_,_,j⟩
    simp only [portion,Portion.integer,Portion.remaining,← j,Nat.mul_div_cancel _ pos,
      Nat.mul_mod_left, and_self]
  · rintro ⟨rfl,k⟩
    rw [k,Nat.add_zero] at e
    exact ⟨a,growth,e⟩

theorem between (z : Facts) (a : Assured z) (growth : z.oldIndex<z.newIndex) :
    calculate {} z=.precision ↔
      (portion z).integer*z.oldIndex < (portion z).amount ∧
      (portion z).amount < ((portion z).integer+1)*z.oldIndex := by
  rw [remainder z a growth]
  obtain ⟨_,_,lo,hi⟩ := division z a
  constructor
  · intro h
    refine ⟨Nat.lt_of_le_of_ne lo ?_,hi⟩
    exact fun k => h ⟨_,k⟩
  · rintro ⟨f,_⟩ ⟨x,m⟩
    have h : calculate {} z=.increased x := (up ..).mpr ⟨a,growth,m⟩
    have e := ((exactUnits _ a growth _).mp h).1
    rw [e,m] at f
    exact Nat.lt_irrefl _ f

theorem sameRatio (z : Facts) (m : Nat) :
    (portion (multiply z m)).amount * (portion z).parts =
      (portion z).amount * (portion (multiply z m)).parts := by
  simp only [portion,multiply,←Nat.mul_assoc]
  rw [Nat.mul_right_comm _ m z.oldIndex]

theorem integerAmount (z : Facts) (a : Assured z) (growth : z.oldIndex<z.newIndex)
    (x : Nat) :
    calculate {} z=.increased x ↔ (portion z).amount=x*(portion z).parts := by
  rw [up];exact ⟨fun h => h.2.2.symm,fun h => ⟨a,growth,h.symm⟩⟩
end Dogma.Maintenance.Ordinary
