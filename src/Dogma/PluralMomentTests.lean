import Dogma.PluralResidual
import Dogma.PluralMailTests
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 18000
namespace Dogma.Plural.External.Tests
open Active Trials

def simultaneous (pos amount : Nat) (person := 20) (u := Effect.fixed) :=
  {hist (sides 2) [wire 2 person amount 10 5] [letter 10 (some pos)] with effect:=u}

theorem samePerson :
    ([4,5,6].map fun i => remaining (simultaneous i 1) 11 20)=[some 1,some 1,some 1] ∧
    ([4,5,6].map fun i => remaining (simultaneous i 2) 10 21)=[some 0,some 0,some 0] ∧
    ask (simultaneous 5 1) 10 20 1=some true ∧ ask (simultaneous 5 1) 11 21 1=some true ∧
    ask (simultaneous 5 1) 11 20 2=some false ∧ ask (simultaneous 5 2) 11 20 1=some false ∧
    ([4,5,6].map fun i => remaining (simultaneous i 1 21) 11 20)=[some 2,none,some 1] ∧
    remaining (simultaneous 5 1 21 .acceptance) 11 20=some 1 ∧
    remaining {simultaneous 5 1 with letters:=[letter 10 (some 5),letter 10 (some 5) .yes 3 21]} 11 20=none ∧
    remaining {simultaneous 5 1 with letters:=[letter 10 (some 5),letter 10 (some 5) .yes 3 20]} 11 20=some 1 := by decide

def openLetter (p : Person) (s := Evidence.unknown) :=
  hist (sides 1) [wire 2 21 1 10 5] [letter p none s]

theorem relevance :
    remaining (openLetter 11) 10 21=some 0 ∧
    remaining (openLetter 10) 10 21=none ∧
    remaining (openLetter 10 .no) 10 21=some 0 ∧
    remaining (openLetter 11 .conflict) 10 21=none ∧
    remaining {openLetter 10 with effect:=.acceptance} 10 21=some 0 ∧
    addressNow {openLetter 11 with cash:=[]} 11 20=none ∧
    addressNow {openLetter 11 with cash:=[]} 10 20=some .choice ∧
    remaining {openLetter 10 with cash:=[wire 2 21 1 10 3]} 10 20=some 0 := by decide

def disputed (n : Nat) :=
  hist (sides 17) [wire 2 21 5 10 5,wire 3 21 n 10 6 11] [letter 10 (some 5)]

theorem withExcess :
    outsideBalance (disputed 17) 10 20=some 0 ∧ account (disputed 17) 10 20=none ∧
    ask (disputed 17) 11 21 1=some false ∧ ask (disputed 17) 10 20 1=some false ∧
    jointAsk (disputed 17) [10,11] 21 1=some false ∧
    outsideBalance (disputed 16) 10 20=none ∧ ask (disputed 16) 10 20 1=none ∧
    outsideBalance (disputed 17) 10 22=none ∧
    outsideBalance {disputed 17 with complete:=.unknown} 11 21=none := by decide

end Dogma.Plural.External.Tests
