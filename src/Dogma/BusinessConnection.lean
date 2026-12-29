import Dogma.Compound




set_option autoImplicit false
namespace Dogma.Interest.Compound.Connection

def text (x : Contract) : Effect :=
  if !x.clause then .absent
  else if x.deposit || x.connected then .exception else .void

theorem literal (x) :
    (text x=.exception ↔ x.clause=true ∧ (x.deposit=true ∨ x.connected=true)) ∧
    (text x=.void ↔ x.clause=true ∧ x.deposit=false ∧ x.connected=false) ∧
    (text x=.absent ↔ x.clause=false) := by
  cases x with
  | mk b u s p => cases b <;> cases u <;> cases s <;> cases p <;> decide

theorem stronger (x) :
    (text x≠effect .contract x ↔
      x.clause=true ∧ x.deposit=false ∧ x.connected=true ∧ x.bothEntrepreneurs=false) ∧
    (effect .status x≠effect .contract x ↔
      x.clause=true ∧ x.deposit=false ∧ x.connected=false ∧ x.bothEntrepreneurs=true) := by
  cases x with
  | mk b u s p => cases b <;> cases u <;> cases s <;> cases p <;> decide

theorem coincide (x) (h : x.connected=x.bothEntrepreneurs) :
    text x=effect .contract x ∧ effect .contract x=effect .status x := by
  obtain ⟨k,l⟩ := stronger x
  rw [h] at k l
  cases s : x.bothEntrepreneurs <;> simp [s] at k l <;> exact ⟨k,l.symm⟩

def linkedOnly : Contract := ⟨false,false,true,true⟩
def triple (x) := (effect .status x,effect .contract x,text x)
theorem tests :
    triple linkedOnly=(.void,.void,.exception) ∧
    triple privateDeal=(.exception,.void,.void) ∧
    triple commercial=(.exception,.exception,.exception) ∧
    triple deposit=(.exception,.exception,.exception) ∧
    triple {deposit with clause:=false}=(.absent,.absent,.absent) ∧
    addition .contract commercial false accrued 10=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Interest.Compound.Connection
