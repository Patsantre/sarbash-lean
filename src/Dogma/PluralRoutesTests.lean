import Dogma.PluralRequests
import Dogma.PluralProjectionTests
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000
namespace Dogma.Plural.External.Schedule.Trial
open Active Active.Trials External.Tests

def sent := [letter 10 none .unknown 1 20,letter 10 (some 6) .yes 2 21]
def sentCash := [wire 5 21 1 10 5,wire 7 20 1 10 7]
def delay : Stay := ⟨[20],⟨10,5⟩,⟨10,7⟩,true,7,17,10⟩
def otherDelay : Stay := ⟨[20],⟨10,4⟩,⟨11,1⟩,true,7,17,11⟩
def caseOf (n : Nat) (v : List Stay := []) (ls := sent) (ws := sentCash) :=
  let c := sides n
  hist {c with atDebt:={c.atDebt with extensions:=v}} ws ls

def oneDebt := caseOf 1
def twoDebt := caseOf 2 [delay]
def twoOpen := caseOf 2
def shield := caseOf 2 [otherDelay]

theorem certainPayment :
    outsideBalance oneDebt 11 21=none ∧
    balance oneDebt 11 21=some 0 ∧ balance oneDebt 10 20=some 0 ∧
    watch oneDebt 11 21 (Portion.payer 10)=some 1 ∧
    watch oneDebt 11 20 (Portion.receiver 20)=none ∧
    ask oneDebt 11 20 1=some false ∧ addressNow oneDebt 11 21=none ∧
    balance {oneDebt with cash:=[wire 5 21 1 10 5]} 11 20=none ∧
    balance {oneDebt with cash:=[wire 7 20 1 10 7]} 11 20=none := by decide

theorem eachAndAll :
    balance twoDebt 11 21=some 1 ∧ balance twoDebt 10 20=some 1 ∧
    watch twoDebt 11 21 (Portion.payer 10)=some 1 ∧
    watch twoDebt 10 20 (Portion.payer 11)=some 0 ∧
    watch twoDebt 10 20 (Portion.receiver 20)=none ∧
    ask twoDebt 10 20 1=some true ∧ ask twoDebt 11 21 1=some true ∧
    ask twoDebt 10 21 2=some false ∧ ask twoDebt 11 20 2=some false ∧
    jointAsk twoDebt [10,11] 21 1=some true ∧ jointAsk twoDebt [11,10] 20 2=some false ∧
    addressNow twoDebt 11 20=some .choice ∧ addressNow twoDebt 10 20=none := by decide

theorem exception :
    ask shield 10 20 1=none ∧ ask shield 11 20 1=some false ∧
    jointAsk shield [11,10] 20 1=some false ∧ jointAsk shield [10,11] 21 1=none ∧
    jointAsk shield [11,12] 20 1=none ∧ jointAsk shield [11,11] 20 1=none ∧
    jointAsk shield [] 20 1=none ∧ ask shield 11 22 1=none ∧
    ask {twoDebt with complete:=.unknown} 11 20 1=none ∧
    balance {twoDebt with cash:=sentCash.reverse} 10 20=none := by decide

theorem timing :
    balance twoOpen 10 20=none ∧
    balance (caseOf 2 [{delay with given:=⟨10,6⟩}]) 10 20=none ∧
    balance (caseOf 2 [{delay with untilTime:=⟨10,6⟩}]) 10 20=none ∧
    balance (caseOf 2 [delay] sent.reverse) 10 21=some 1 ∧
    balance {twoOpen with clock:=.presentation} 11 21=none ∧
    balance {twoOpen with effect:=.acceptance} 11 21=some 0 ∧
    ([4,5,6,7].map fun t => balance
      (caseOf 2 [delay] [letter 10 (some t) .yes 1 20,letter 10 (some 6) .yes 2 21]) 10 21)=
      [some 1,some 1,some 1,some 1] := by decide

end Dogma.Plural.External.Schedule.Trial
