import Dogma.BillRights
import Dogma.BillHistory
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 6300
namespace Dogma.Interest.Bonds.More.Trial
open Bonds (period)
def day (d : Nat) (es : Events:=[]) (r:=1) : Interval := ⟨d,.agreed r,es⟩
def inspect (ks : List Interval) (p:=Bonds.period) :=
  (run p line ks).map fun s => (s.capital,s.balance,s.accrued,s.tendered,s.excess)
def atTwo (n : Nat) (p:=Bonds.period) := inspect [day 2 [next n]] p
def both (ks : List Interval) :=
  (rights Bonds.period line ks).map fun a => (a.1.map Bond.units,a.2.map Bond.units)
def a := {next 4 with uid:=81}
def b := {next 6 with uid:=82,time:=⟨2,3⟩}
def c := {next 10 with uid:=83,time:=⟨3,1⟩}
def again := {c with uid:=82}
def foreignFee := {earlierFee with deal:=23}

theorem increasing :
    inspect []=some (100,10,0,0,0) ∧
    inspect [day 2]=some (100,20,10,0,0) ∧
    inspect [day 2,day 3]=some (100,30,20,0,0) ∧
    inspect [day 3]=some (100,30,20,0,0) ∧
    inspect [day 2 [] 2]=some (100,30,20,0,0) ∧
    inspect [day 2,day 2]=none ∧ inspect [day 1]=none ∧
    inspect [⟨2,.unclear,[]⟩]=none := by
  repeat' first | apply And.intro | rfl

theorem rank :
    atTwo 10=some (100,10,10,10,0) ∧ atTwo 10 change=some (90,19,9,10,0) ∧
    atTwo 20=some (90,9,9,20,0) ∧ atTwo 12=none ∧
    atTwo 110=some (0,0,0,110,0) ∧ atTwo 120=some (0,0,0,120,10) ∧
    both [day 2 [next 110]]=some (none,none) ∧
    both [day 2 [next 10] 0]=some (some 100,none) ∧
    rights change line [day 2 [next 100]]=some (none,some (two change 0 10).charge) := by
  repeat' first | apply And.intro | rfl

theorem ledger :
    inspect [day 2 [a,b],day 3 [c]]=some (100,10,20,20,0) ∧
    inspect [day 2 [a,b],day 3 [again]]=none ∧
    inspect [day 2 [a,b],day 3 [b]]=none ∧
    inspect [day 2 [a,c]]=none ∧ inspect [day 2 [b,a]]=none ∧
    inspect [day 2 [{b with what:={b.what with giver:=33}}]]=none ∧
    inspect [day 2 [asFee 10]]=none ∧
    inspect [day 2] (priorPayment foreignFee)=some (100,20,10,0,0) ∧
    inspect [day 2] (priorPayment earlierFee)=none ∧
    inspect [day 2 [{asFee 10 with deal:=24}]]=some (100,20,10,0,0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Interest.Bonds.More.Trial
