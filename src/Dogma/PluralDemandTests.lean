import Dogma.PluralDemand
import Dogma.ActiveLettersTests
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 5000
namespace Dogma.Plural.External.Tests
open Active Trials

def sides (n : Nat) (p := true) (h := true) (scale := 1)
    (o := Object.money 1) (indiv := false) : Case :=
  let a := Fractions.book n
  {atDebt:={a with debt:={a.debt with payers:={agreed:=p},holders:={agreed:=h,indivisible:=indiv}, file:={a.debt.file with object:=o}}},scale:=scale}
def hist (c : Case) (ws : List Wire := []) (ls : List Mail.Packet := []) : History :=
  {c:=c,cash:=ws,letters:=ls,asOf:=day 10,complete:=.yes}
def paid40 := wire 3 20 40 10 2
def paid60 := wire 4 21 60 10 4 11
def more := wire 5 20 9 10 5 11
def a := hist (sides 100)
def b := hist (sides 100) [paid40]
def c := hist (sides 100) [paid40,paid60]
def d := hist (sides 100) [paid40,paid60,more]
def remaining (x : History) (p k : Person) := (account x p k).map Statement.balance

theorem either :
    jointAsk a [10,11] 20 100=some true ∧ jointAsk a [10] 21 100=some true ∧
    jointAsk a [11] 20 100=some true ∧ jointAsk a [11] 20 101=some false ∧
    jointAsk b [10,11] 21 60=some true ∧ jointAsk b [10] 20 60=some true ∧
    jointAsk b [11] 20 60=some true ∧ jointAsk b [11] 21 61=some false ∧
    jointAsk b [11,10] 20 1=some true ∧ jointAsk b [11,10] 20 0=some false ∧
    ask c 10 20 1=some false ∧ jointAsk c [11,10] 21 1=some false ∧
    remaining c 11 21=some 0 ∧ remaining c 10 21=some 0 ∧
    account d 10 21=some ⟨1,100,0,[⟨paid40,40⟩,⟨paid60,60⟩],9⟩ ∧
    account d 11 20=account d 10 21 := by decide

theorem guard :
    jointAsk a [] 20 60=none ∧ jointAsk a [10,10] 20 60=none ∧
    jointAsk a [10,9] 20 60=none ∧ jointAsk a [10] 22 60=none ∧
    account {b with complete:=.unknown} 10 20=none ∧
    account {b with cash:=[paid40,paid40]} 10 20=none ∧
    account {b with cash:=[paid60,paid40]} 10 20=none ∧
    account {b with cash:=[paid40,{paid60 with uid:=3}]} 10 20=none ∧
    account {b with cash:=[paid40,{paid60 with time:=paid40.time}]} 10 20=none ∧
    account {b with cash:=[wire 3 20 40 10 2 12]} 10 20=none ∧
    account {b with cash:=[wire 3 22 40 10 2]} 10 20=none ∧
    account {b with cash:=[wire 3 20 40 10 2 10 (.money 2)]} 10 20=none ∧
    account {b with cash:=[paid40,{paid60 with deal:=18}]} 10 20=account b 10 20 ∧
    account {b with cash:=[paid40,{paid60 with what:={paid60.what with forKey:=8}}]} 10 20=account b 10 20 ∧
    account {c with asOf:=⟨10,3⟩} 10 20=account b 10 20 := by decide

def two := wire 6 20 2 10 2
def splitD := hist (sides 5 false true 2) [two]
def splitC := hist (sides 5 true false 2) [two]
def splitBoth := hist (sides 5 false false 2) [two]

theorem portions :
    amountOf splitD.c 10 20=some ⟨5,2⟩ ∧ amountOf splitC.c 10 20=some ⟨5,2⟩ ∧
    remaining splitD 10 20=some 3 ∧ remaining splitD 10 21=some 3 ∧
    remaining splitD 11 20=some 5 ∧ remaining splitD 11 21=some 5 ∧
    remaining splitC 10 20=some 3 ∧ remaining splitC 11 20=some 3 ∧
    remaining splitC 10 21=some 5 ∧ remaining splitC 11 21=some 5 ∧
    jointAsk splitD [10,11] 20 3=none ∧ jointAsk splitC [10,11] 20 3=some true ∧
    jointAsk splitC [10,11] 20 4=some false ∧ jointAsk splitC [10,11] 21 5=some true ∧
    ask splitD 10 21 3=some true ∧ ask splitD 10 20 4=some false ∧
    account splitBoth 10 20=none ∧ ticks (sides 5 false true 1) 11 21=none ∧
    amountOf (sides 5 false true 1) 11 21=some ⟨5,2⟩ ∧
    account {splitD with c:={splitD.c with scale:=0}} 10 20=none := by decide

def different : Case :=
  {splitC.c with owners:=some ⟨7,17,.holders,[(20,1),(21,4)],.law,true⟩}
def equipment := sides 1 false false 10 (.thing 2) true
def delivery := wire 1 20 10 10 2 11 (.thing 2)
theorem exceptions :
    remaining (hist different [two]) 10 20=some 0 ∧ remaining (hist different [two]) 11 21=some 8 ∧
    jointAsk (hist equipment) [10,11] 20 10=some true ∧ ask (hist equipment) 11 21 9=some false ∧
    remaining (hist equipment [delivery]) 10 21=some 0 ∧
    account (hist equipment [wire 1 20 9 10 2 11 (.thing 2)]) 11 20=none ∧
    account (hist equipment [wire 1 20 10 10 2 11]) 11 20=none := by decide

end Dogma.Plural.External.Tests
