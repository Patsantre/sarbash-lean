import Dogma.PluralOpenTests
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 22000
namespace Dogma.Plural.External.Tests
open Active Trials

def maybeOne := unsure 1 21
def oneCommon := unsure 1 21 .first [fixed20]

theorem atLeastOne :
    account maybeOne 10 20=none ∧ bounds maybeOne 11 21=some (1,2) ∧
    ask maybeOne 10 20 1=some true ∧ ask maybeOne 11 21 1=some true ∧
    ask maybeOne 10 20 0=some false ∧ ask maybeOne 10 20 2=none ∧
    ask maybeOne 10 20 3=some false ∧ jointAsk maybeOne [10,11] 21 1=some true ∧
    jointAsk maybeOne [10,11] 21 2=none ∧ jointAsk maybeOne [10,11] 21 3=some false ∧
    addressNow maybeOne 10 21=none ∧ addressNow maybeOne 11 20=some .choice ∧
    addressNow oneCommon 10 21=some (.only 20) ∧
    addressNow (unsure 2 21) 11 20=none ∧
    ask {maybeOne with complete:=.unknown} 11 21 1=none ∧
    ask {maybeOne with cash:=maybeOne.cash++maybeOne.cash} 11 21 1=none ∧
    ask maybeOne 11 29 1=none ∧ ask maybeOne 12 20 1=none ∧
    ask {maybeOne with c:={maybeOne.c with scale:=0}} 11 21 1=none := by decide

theorem extremes :
    bounds (simultaneous 4 1 21) 11 21=some (2,2) ∧
    bounds (simultaneous 5 1 21) 11 21=some (1,2) ∧
    bounds (simultaneous 6 1 21) 11 21=some (1,1) ∧
    ask (simultaneous 5 1 21) 11 21 1=some true ∧
    ask (simultaneous 5 1 21) 11 21 2=none ∧
    ask (simultaneous 5 1 21) 11 21 3=some false ∧
    addressNow (simultaneous 5 1 21) 11 21=some .choice ∧
    addressNow (simultaneous 5 1 21) 10 21=some (.only 20) ∧
    bounds (disputed 16) 11 20=some (0,1) ∧ bounds (disputed 17) 10 20=some (0,0) := by decide
end Dogma.Plural.External.Tests
