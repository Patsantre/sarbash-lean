import Dogma.ContinuationThingTests



set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 16000
namespace Dogma.ContinuationThing.Tests

def afterAt (p : Nat) (who := 4) := {late 1 who with time:=⟨1,p⟩}
def deliveredAt (p : Nat) (who := 4) := pair death ⟨[],[afterAt p who]⟩

theorem onePosition :
    summary (deliveredAt 4)=none ∧
    summary (deliveredAt 5)=some (0,4,.thing 42,2,1,.ordinary) ∧
    summary (deliveredAt 5 0)=none ∧
    summary (pair death ⟨[early],[afterAt 5]⟩)=some (0,4,.thing 42,1,0,.ordinary) ∧
    summary (pair death ⟨[early],[{afterAt 5 with uid:=89}]⟩)=none ∧
    summary (pair death ⟨[],[{afterAt 5 with what:={late.what with object:=.thing 43}}]⟩)=none := by
  repeat' first | apply And.intro | rfl

theorem priceIsNotLoss :
    claim (deliveredAt 5) atPrice=some .unknown ∧
    claim (deliveredAt 5) (proven 0)=some (.known none) ∧
    claim (deliveredAt 5) (proven 4)=money 4 ∧
    claim (deliveredAt 5) (proven 6)=money 5 ∧
    claim (material (deliveredAt 5)) (proven 6)=goods 1 := by
  repeat' first | apply And.intro | rfl

end Dogma.ContinuationThing.Tests
