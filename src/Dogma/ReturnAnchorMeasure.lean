import Dogma.ReturnAnchorTests
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.ReturnAnchor.Tests
def askRight (file : File) (p : Pledge) (q : Option Bool) (doc := 40) :=
  answer .risk file p q doc 70 (.thing 77) undo
def wrongMeasure := {whole with limit := .upTo (.money 1) 2}
def returnAll := input (mixed (back 3))
def noLimit := {whole with limit := .unspecified}

theorem boundary :
    askRight partialFile whole none = some [afterTwo .propertyOpen] ∧
    askRight partialFile whole (some false) = some [afterTwo .outsideProperty] ∧
    askRight partialFile whole (some true) = some [afterTwo (.covered 1)] ∧
    askRight partialFile wrongMeasure (some true) = some [afterTwo .unmeasured] ∧
    askRight partialFile noLimit (some true) = some [afterTwo .unmeasured] ∧
    askRight partialFile whole (some true) 41 = some [] ∧
    askRight returnAll whole none = some [row ⟨3,0,0⟩ .discharged] ∧
    askRight returnAll wrongMeasure (some true) = some [row ⟨3,0,0⟩ .discharged] := by
  repeat' first | apply And.intro | rfl
end Dogma.ReturnAnchor.Tests
