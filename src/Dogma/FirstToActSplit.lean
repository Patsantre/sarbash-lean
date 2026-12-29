import Dogma.FirstToActTests
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
namespace Dogma.FirstToAct.Tests
open ExchangeTime

def topUp (atTime : Moment) := take (bill 80) 1 4 ⟨10,0⟩ atTime
def crossing (t : Moment) := half [money 39,topUp t]

theorem laterReceipt :
    datesAt (half [money 39,offered (topUp ⟨10,3⟩)]) = some (1,40,some 10,none) ∧
    datesAt (crossing ⟨10,3⟩) = some (1,40,some 10,some ⟨11,13⟩) ∧
    datesAt (crossing ⟨11,0⟩) = some (1,40,some 10,some ⟨12,14⟩) ∧
    datesAt (half [money 39,topUp ⟨10,3⟩,topUp ⟨11,0⟩]) = none := by
  repeat' first | apply And.intro | rfl

theorem actualQuantity (w : Way) :
    past (half [money 44,offered (goods 100)]) w 45=some true ∧
    past (half [money 44,offered (goods 100)]) w 46=some false ∧
    past (half [money 44,goods 56]) w 45=some false ∧
    past (half [money 44,goods 56]) w 44=some true := by
  cases w <;> repeat' first | apply And.intro | rfl
end Dogma.FirstToAct.Tests
