import Dogma.AskedDeliveryTests


set_option autoImplicit false
namespace Dogma.AskedDelivery.Tests
def sixty := {lot 61 60 with uid:=7,time:=⟨8,7⟩}
def end39 := lot 61 39
def steps := [sixty,end39]

theorem threeParts :
    showCase (history (steps++[latePiece])) (record steps) = some (.short,1,0,.party 10) ∧
    showCase (history (steps++[latePiece])) (record [end39]) = some (.short,1,0,.needFact) ∧
    showCase (history (steps++[latePiece])) {record steps with special:=shortageLaw} =
      some (.short,1,0,.party 30) ∧
    showCase (history (steps++[latePiece])) {record steps with special:=substitutionLaw} =
      some (.short,1,0,.party 10) ∧
    showCase (history (steps++[latePiece])) {record steps with link:={link with caused:=.no}} =
      some (.short,1,0,.absent) ∧
    showCase (history (steps++[lateAlien])) (record steps) = some (.short,1,1,.party 10) := by
  repeat' first | apply And.intro | rfl
end Dogma.AskedDelivery.Tests
