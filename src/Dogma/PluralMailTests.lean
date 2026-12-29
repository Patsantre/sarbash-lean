import Dogma.PluralDemandTests
import Dogma.PluralTransfer
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5600
namespace Dogma.Plural.External.Tests
open Active Trials

def letter (who : Person) (received : Option Nat) (proof := Evidence.yes) (id := 1)
    (byParty := 20) : Mail.Packet :=
  let p := Mail.Tests.ask byParty id 4 received proof
  {p with notice:={p.notice with what:={p.notice.what with toWhom:=who}}}

def showMail (ls : List Mail.Packet) (d : Person) (scale := 1) (basis := DemandTime.Clock.receipt)
    (u := Effect.fixed) (v := Priority.first) (debt := 100) (amount := 100) (joint := true) : History :=
  {hist (sides debt joint true scale) [wire 3 21 amount 10 5 d] ls with clock:=basis,effect:=u,priority:=v}

def toSecond := letter 11 (some 4)
def afterSecond := letter 11 (some 6)
def second := showMail [toSecond] 11
def lettersOnly := {second with cash:=[]}
def bothLetters := [toSecond,letter 11 (some 5) .yes 2 21]

theorem demands :
    addressNow lettersOnly 11 21=some (.only 20) ∧
    addressNow lettersOnly 10 21=some .choice ∧
    ask lettersOnly 11 21 100=some true ∧
    addressNow {lettersOnly with asOf:=⟨10,3⟩} 11 20=some .choice ∧
    addressNow {lettersOnly with asOf:=⟨10,4⟩} 11 20=some (.only 20) ∧
    remaining second 10 20=some 100 ∧
    remaining {second with effect:=.acceptance} 10 20=some 0 ∧
    remaining (showMail [toSecond] 10) 11 20=some 0 ∧
    remaining (showMail [afterSecond] 11) 10 20=some 0 ∧
    remaining (showMail [afterSecond] 11 1 .presentation) 10 20=some 100 ∧
    remaining (showMail [letter 11 (some 5)] 11) 10 20=none ∧
    remaining (showMail [letter 11 (some 5)] 10) 10 20=some 0 ∧
    remaining (showMail [letter 11 (some 3)] 11) 10 20=none ∧
    remaining (showMail [letter 11 none .no] 11) 10 20=some 0 ∧
    remaining (showMail [letter 11 none .unknown] 11) 10 20=none ∧
    remaining (showMail [letter 11 none .unknown] 11 1 .presentation) 10 20=some 100 ∧
    remaining (showMail [letter 11 (some 4) .yes 3] 11) 10 20=none := by decide

def clash := [toSecond,letter 11 (some 4) .yes 2 21]
def later := bothLetters
def orderedMail (v : Priority) : History :=
  {hist (sides 100) [wire 4 20 100 10 6 11] later with priority:=v}

theorem priorities :
    remaining (showMail clash 11) 11 21=none ∧
    remaining (showMail clash 11 1 .receipt .acceptance) 11 20=some 0 ∧
    remaining (orderedMail .first) 10 21=some 0 ∧ remaining (orderedMail .all) 10 21=none ∧
    remaining {orderedMail .all with effect:=.acceptance} 10 21=some 0 ∧
    remaining {orderedMail .first with letters:=later.reverse} 11 20=some 0 ∧
    remaining (hist (sides 100) [wire 4 20 100 10 2 11,wire 5 21 5 10 6 11] clash) 10 20=some 0 ∧
    remaining (hist (sides 100) [wire 4 20 99 10 2 11,wire 5 21 5 10 6 11] clash) 10 20=none := by decide

def severalLetters (v : Priority) (d : Nat) :=
  showMail [toSecond] d 2 .receipt .fixed v 5 5 false

theorem changeSides :
    remaining (severalLetters .first 11) 11 20=some 5 ∧ remaining (severalLetters .all 11) 11 21=some 5 ∧
    remaining (severalLetters .first 10) 10 20=some 0 ∧ remaining (severalLetters .first 10) 11 20=some 5 ∧
    remaining (showMail [] 11 1 .receipt .fixed .first 100 50 false) 11 20=some 0 ∧
    remaining (showMail [] 11 1 .receipt .fixed .first 100 50 false) 10 21=some 50 ∧
    remaining (showMail [] 11) 10 20=some 0 ∧ addressNow (showMail [] 11) 11 21=none ∧
    remaining (showMail [letter 12 (some 4)] 11) 11 20=some 0 ∧
    remaining (showMail [letter 11 (some 4) .yes 1 23] 11) 11 20=some 0 ∧
    remaining (showMail [{toSecond with notice:={toSecond.notice with deal:=18}}] 11) 11 20=some 0 := by decide
end Dogma.Plural.External.Tests
