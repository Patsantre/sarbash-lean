import Dogma.SuretyAmendment
set_option autoImplicit false
namespace Dogma.Personal.Amend.Ceiling



inductive Reach where | increase | changed | original deriving Repr, DecidableEq

def applies (r : Reach) (c : Change) (cut : Nat) : Bool :=
  match r with
  | .increase => false
  | .changed => decide (c.day ≤ cut)
  | .original => true

def enforce (r : Reach) (c : Change) (p : Advance) (cut : Nat) (t : Terms) :=
  if applies r c cut && p.explicit then
    {t with amount:=min t.amount (p.maxAmount.getD t.amount)}
  else t

def exposure (r : Reach) (v : Scope) (a : Terms) (c : Change) (p : Advance)
    (xs : List Specific) (cut known : Nat) :=
  let z := terms v a c p xs cut known
  (z.1,enforce r c p cut z.2)

theorem limitedBy (r v a c) (p : Advance) (xs cut known m)
    (bound : p.maxAmount = some m) (explicit : p.explicit = true)
    (h : applies r c cut = true) :
    let prev := terms v a c p xs cut known
    let z := exposure r v a c p xs cut known
    z.1 = prev.1 ∧ z.2.date = prev.2.date ∧ z.2.amount = min prev.2.amount m ∧
    z.2.amount ≤ m ∧ z.2.amount ≤ prev.2.amount := by
  simp [exposure,enforce,explicit,h,bound,Option.getD,Nat.min_le_left,Nat.min_le_right]

theorem stillOld (v a) (c : Change) (p xs cut known) (h : cut < c.day) :
    exposure .changed v a c p xs cut known = (a,a) := by
  simp [exposure,enforce,terms,applies,h,Nat.not_le_of_gt h]

theorem originalReading (v a c p xs cut known) :
    exposure .increase v a c p xs cut known = terms v a c p xs cut known := rfl

def sample (r : Reach) (cut : Nat) (xs : List Specific := []) :=
  exposure r .whole ⟨105,12⟩ ⟨8,4,⟨102,24⟩,false,false⟩ ⟨true,some 99,some 24⟩ xs cut 5

theorem three :
    sample .increase 5 = (⟨102,24⟩,⟨102,24⟩) ∧
    sample .changed 5 = (⟨102,24⟩,⟨99,24⟩) ∧
    sample .changed 5 [⟨8,5,4⟩] = (⟨102,24⟩,⟨99,24⟩) ∧
    sample .changed 3 = (⟨105,12⟩,⟨105,12⟩) ∧
    sample .original 3 = (⟨105,12⟩,⟨99,12⟩) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Amend.Ceiling
