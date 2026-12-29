import Dogma.PriorCut
import Dogma.PriorAccountTests
set_option autoImplicit false
namespace Dogma.Venue.Bank.Prior.Tests
open Checks

def late (n : Nat) := {message 220 2 with uid:=n,time:=⟨11,0⟩}
def atCut (t : Moment) (n : Nat) :=
  let l := late n
  let m := {moved with notified:=some l.time}
  let x := {wire with message:=some l}
  let k := {balance 37 with atDate:=t}
  (observedCost m t bill (switchTo beside) x,observedRisk m t bill (switchTo beside) x defaulted k)

theorem laterLetter :
    atCut nowAt 62=(some (20,10,10),some (20,63)) ∧
    atCut nowAt 62=atCut nowAt 63 ∧
    atCut ⟨11,0⟩ 62=(some (20,10,10),none) ∧
    atCut ⟨11,0⟩ 63=(some (20,10,10),some (20,63)) ∧
    atCut nowAt 55=atCut nowAt 63 ∧ atCut ⟨11,0⟩ 55=(none,none) := by
  repeat' first | apply And.intro | rfl

def conflict (m u : Moment) :=
  let x := {wire with message:=some {message 220 2 with time:=u}}
  observedRisk {moved with notified:=some m} nowAt bill (switchTo beside) x defaulted (balance 0)

theorem visible :
    conflict ⟨9,0⟩ ⟨11,0⟩=none ∧ conflict ⟨11,0⟩ ⟨9,0⟩=none ∧
    conflict ⟨9,1⟩ ⟨9,1⟩=none ∧ conflict ⟨9,2⟩ ⟨9,2⟩=some (20,100) ∧
    conflict ⟨11,2⟩ ⟨11,1⟩=some (20,100) ∧
    observedRisk moved nowAt bill (switchTo beside) {wire with knowsChange:=none}
      defaulted (balance 0)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Venue.Bank.Prior.Tests
