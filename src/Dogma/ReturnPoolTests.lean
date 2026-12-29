import Dogma.ReturnPool
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
namespace Dogma.ReturnAnchor.Pool.Tests
open Dogma.ReturnAnchor.Tests (input transfer price undo whole wrongMeasure forTransfer partialFile)
open One.History.ReturnLog

def slice (key pos n : Nat) : Row :=
  ⟨⟨key,17,⟨1,pos⟩,7,20,10,.right 9,n⟩,.original⟩

def ret (key pos target n : Nat) : Row :=
  ⟨⟨key,17,⟨1,pos⟩,target,10,20,.right 9,n⟩,.repayment⟩

def two (rs : List Row) := input ⟨transfer,price,.invalidated,some true,⟨1,2⟩,
  [slice 51 1 2,slice 54 2 1] ++ rs,⟨1,4⟩⟩
def follow (k : Key) := two [ret 53 3 51 1,ret 55 4 k 1]
def a := {undo with units := 2}
def b := {undo with key := 54,source := 54,units := 1}
def claim (f : File) (p := whole) (q : Option Bool := some true) :=
  report .joint f p q



theorem addresses :
    entries (follow 54) = none ∧ entries (follow 51) = none ∧
    claim (follow 54) = some ([(a,⟨1,1,0⟩),(b,⟨1,0,0⟩)],some (.covered 1)) ∧
    claim (follow 51) = some ([(a,⟨2,0,0⟩),(b,⟨0,1,0⟩)],some (.covered 1)) ∧
    claim (two [ret 53 3 54 1,ret 55 4 54 1]) = none ∧
    claim (two [ret 53 3 51 2,ret 55 4 54 1]) =
      some ([(a,⟨2,0,0⟩),(b,⟨1,0,0⟩)],some .discharged) := by
  repeat' first | apply And.intro | rfl

def finding (f : File) (p := whole) (q : Option Bool := some true) :=
  (claim f p q).map Prod.snd


theorem once :
    resolve .joint (two []) whole (some true) ⟨0,2,0⟩ = .covered 2 ∧
    resolve .joint (two []) whole (some true) ⟨0,1,0⟩ = .covered 1 ∧
    claim (two []) = some ([(a,⟨0,2,0⟩),(b,⟨0,1,0⟩)],some (.covered 2)) ∧
    finding (two []) {whole with limit := .unlimited} = some (some (.covered 3)) ∧
    finding (two []) wrongMeasure = some (some .unmeasured) ∧
    finding (two []) whole none = some (some .propertyOpen) ∧
    finding (two []) whole (some false) = some (some .outsideProperty) ∧
    finding (two []) forTransfer = some (some .unlinked) ∧
    claim partialFile = some ([(undo,⟨2,1,0⟩)],some (.covered 1)) := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    claim {two [] with document := fun k => if k = 54 then none else some 40} = none ∧
    claim {two [] with document := fun k => if k = 54 then some 41 else some 40} =
      some ([(a,⟨0,2,0⟩)],some (.covered 2)) ∧
    claim {two [] with document := fun _ => some 41} = some ([],none) ∧
    claim (two [ret 53 3 51 1,ret 53 4 54 1]) = none ∧
    claim (two [ret 53 3 55 1]) = none ∧
    finding (two [ret 53 3 51 1,ret 55 5 54 1]) = some (some (.covered 2)) := by
  repeat' first | apply And.intro | rfl

end Dogma.ReturnAnchor.Pool.Tests
