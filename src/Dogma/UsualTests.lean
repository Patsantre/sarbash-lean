import Dogma.UsualStudy
set_option autoImplicit false
namespace Dogma.Usual.Tests
open Origin

def obligation (k : Key) (g : Ground) : Bond :=
  ⟨k,71,k,g,20,10,.doAct,.money 1,30⟩

def bySelf (k : Key) : Case :=
  ⟨obligation k .unilateral,⟨true,.unilateral,.none⟩,some 20,[],none⟩

def other (k : Key) : Case :=
  let x := bySelf k
  { x with maker:=some 40,powers:=[⟨.statute,⟨40,none,.create x.debt⟩⟩] }

def occurrence (k : Key) : Case :=
  ⟨obligation k .statute,⟨true,.event,.code⟩,none,[],none⟩

def uncertain (k : Key) : Case :=
  ⟨obligation k .enrichment,⟨true,.unsupportedGain,.none⟩,none,[],none⟩

def inputA := [bySelf 1,other 2,bySelf 3,occurrence 4,occurrence 5]
def inputB := [bySelf 1,other 2,other 3,occurrence 4,occurrence 5,occurrence 6,occurrence 7]

theorem opposite (v : Reading) :
    study v inputA=some ⟨5,some .yes,3,some .yes⟩ ∧
    study v inputB=some ⟨7,some .no,3,some .no⟩ ∧
    study v [bySelf 1,other 2,other 3]=some ⟨3,some .yes,3,some .no⟩ ∧
    study v [bySelf 1,occurrence 2,occurrence 3]=some ⟨3,some .no,1,some .yes⟩ := by
  cases v <;> decide

theorem not_from_power (v : Reading) :
    ¬(∀ xs, Admissible v xs → single xs≠[] →
        (summarize xs).maker=some .yes) := by
  intro h
  have validB := ((outcome ..).mp (opposite v).2.1).1
  have e := h inputB validB (by decide)
  have n : (summarize inputB).maker=some .no := by decide
  rw [n] at e
  cases e

theorem boundary (v : Reading) :
    study v []=some ⟨0,none,0,none⟩ ∧
    study v [occurrence 1]=some ⟨1,some .no,0,none⟩ ∧
    study v [bySelf 1,other 2]=some ⟨2,some .yes,2,some .no⟩ ∧
    study v [bySelf 1,occurrence 2]=some ⟨2,some .no,1,some .yes⟩ ∧
    study v [bySelf 1,occurrence 2,uncertain 3]=some ⟨3,some .unknown,1,some .yes⟩ ∧
    study v [bySelf 1,bySelf 2,uncertain 3]=some ⟨3,some .yes,2,some .yes⟩ ∧
    study v [occurrence 1,occurrence 2,uncertain 3]=some ⟨3,some .no,0,none⟩ := by
  cases v <;> decide

theorem wrong (v : Reading) :
    study v [bySelf 1,other 1]=none ∧
    study v [bySelf 1,bySelf 1]=none ∧
    study v [{other 1 with powers:=[]}]=none ∧
    study v [{other 1 with debt:={obligation 1 .unilateral with units:=31}}]=none ∧
    study v [{bySelf 1 with byAction:=some false}]=none ∧
    study v [{bySelf 1 with fact:=⟨false,.unilateral,.none⟩}]=none ∧
    study v [{bySelf 1 with debt:={obligation 1 .unilateral with units:=20000}},other 2]
      =some ⟨2,some .yes,2,some .no⟩ := by
  cases v <;> decide

theorem sources :
    let event := {occurrence 3 with fact:=⟨true,.event,.otherLaw⟩}
    study .quote [bySelf 1,event]=none ∧
    study .explanation [bySelf 1,event]=some ⟨2,some .no,1,some .yes⟩ := by
  dsimp
  decide

end Dogma.Usual.Tests
