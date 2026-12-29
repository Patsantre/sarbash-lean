import Dogma.BilateralSides
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Bilateral.Sides
open Parties

def involved (d : Deal) (p : Person) (b : Side) (r : Reading) (xs : List Link) :=
  (b.ids.any fun q => existsLink d p q r xs) &&
  (b.ids.any fun q => existsLink d q p r xs)

def exercise (a b : Side) (d : Deal) (r : Reading) (xs : List Link) :=
  a.ids.all fun p => involved d p b r xs

def Each (a b : Side) (d : Deal) (r : Reading) (xs : List Link) : Prop :=
  ∀ p∈a.ids, (∃ q∈b.ids, Direction d p q r xs) ∧ (∃ q∈b.ids, Direction d q p r xs)

theorem each (a b d r xs) : exercise a b d r xs=true ↔ Each a b d r xs := by
  simp [exercise,involved,List.all_eq_true,List.any_eq_true,direction_iff,Each]

def strict (s : Pair) (d : Deal) (r : Reading) (xs : List Link) :=
  valid s d xs && exercise s.left s.right d r xs && exercise s.right s.left d r xs

theorem everyone (s d r xs) : strict s d r xs=true ↔
    Within s d xs ∧ Each s.left s.right d r xs ∧ Each s.right s.left d r xs := by
  simp [strict,within,each,and_assoc]

theorem weaker (s d r xs) (h : strict s d r xs=true) :
    inspect s d r xs=some true := by
  obtain ⟨u,p,q⟩ := (everyone ..).mp h
  exact (bilateral ..).mpr ⟨u,⟨s.left.one,by simp [Side.ids],(p s.left.one (by simp [Side.ids])).1⟩,
    ⟨s.right.one,by simp [Side.ids],(q s.right.one (by simp [Side.ids])).1⟩⟩


def reciprocal (s d xs) (givenForEachOther : Bool) :=
  (inspect s d .performances xs).map (· && givenForEachOther)

theorem conditional (s d xs k) :
    reciprocal s d xs k=some true ↔ Within s d xs ∧
      Bearing d s.left s.right .performances xs ∧
      Bearing d s.right s.left .performances xs ∧ k=true := by
  have e : reciprocal s d xs k=some true ↔
      inspect s d .performances xs=some true ∧ k=true := by
    unfold reciprocal
    cases inspect s d .performances xs with
    | none => simp
    | some b => cases b <;> cases k <;> decide
  rw [e,bilateral,and_assoc,and_assoc]

end Dogma.Bilateral.Sides
