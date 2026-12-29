import Dogma.InternalFacts
set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Internal
open Mixed Life.Ledger

def full (v : Reading) := v==.full
def path (v : Reading) (y : Nat) := Path.incomingRight y (full v)



def ground (a b : Evidence) (v : Reading) (m : Nat) (k : Option Nat) : E.Transition :=
  match exception a b with
  | some (.excluded .yes _) => .byAgreement
  | some (.excluded _ .yes) => .byNature
  | none => match k with
    | some j => .forD (m-j) (full v)
    | none => .open
  | _ => .open

def reasons (x : Record) (t : Timing) (f : Facts) (v : Reading) : E.Grounds :=
  {transfer:=ground (agreement x t f.file) f.file.nature v (amount x) f.own}

theorem appropriate (a b v m k y) :
    ground a b v m k=.forD y (full v) ↔
       a=.no ∧ b=.no ∧ ∃ j,k=some j ∧ y=m-j := by
  cases a <;> cases b <;> cases k <;> simp [ground,exception,eq_comm]

theorem liability (x t f v y) :
    E.status (reasons x t f v) (path v y)=.supported ↔
    f.file.complete=.yes ∧ (¬∃ p,Deal x t f.file p) ∧
      f.file.nature=.no ∧ ∃ j,f.own=some j ∧ y=amount x-j := by
  have e (u : E.Transition) :
      E.status {transfer:=u} (path v y)=.supported ↔ u=.forD y (full v) := by
    cases u <;> simp [E.status,E.basis,path,Option.any]
    simp [eq_comm]
  simp only [reasons,e,appropriate,(agreed ..).2,and_assoc]

def Admissible (x : Record) (t : Timing) (f : Facts) :=
  Valid x ∧ Supports x t f

theorem entitlement (x t f v y) :
    result x t f v=some (.claim y) ↔
    Admissible x t f ∧ (v=.part ∨ amount x=face x) ∧ 0<y ∧ y≤amount x ∧
    E.status (reasons x t f v) (path v y)=.supported := by
  rw [liability]
  constructor
  · intro h
    obtain ⟨⟨a,b,c,d,e⟩,p,k,l,u,j⟩ := (attributed ..).mp h
    refine ⟨⟨a,b⟩,p,u,?_,c,d,e,k,l,?_⟩
    · rw [← j];exact Nat.le_add_left _ _
    rw [←j,Nat.add_sub_cancel_left]
  rintro ⟨⟨a,b⟩,p,u,_,c,d,e,k,l,rfl⟩
  apply (attributed ..).mpr
  exact ⟨⟨a,b,c,d,e⟩,p,k,l,u,Nat.add_sub_of_le (b.2.2.2 k l)⟩
end Dogma.Assumption.Takeover.Internal
