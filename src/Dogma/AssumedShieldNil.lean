import Dogma.AssumedCoverTests
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 9200000
namespace Dogma.Assumption.Protection.Backup.Tests
open Life.Surety

def waitAt (n : Nat) := take (papers []) .fixed .dispatch .byPerson (third personal n none 5)
def emptyDebt : Option Backup.Answer := some ⟨some false,none,some 0⟩

theorem lastUnit :
    waitAt 99=waiting ∧ waitAt 100=emptyDebt ∧
    review [unknown] .permission 99=waiting ∧ review [unknown] .permission 100=emptyDebt ∧
    review [unknown] .permission 100 true=some ⟨some true,none,some 0⟩ ∧
    review [agreed] .permission 99=yes 1 ∧ review [agreed] .permission 100=yes 0 ∧
    take (papers []) .fixed .dispatch .byPerson
      (third {personal with instrument:={personal.instrument with principalLimit:=some 0}} 0 none 5)
      =emptyDebt := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Protection.Backup.Tests
