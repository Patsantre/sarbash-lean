import Dogma.SaleTitles
set_option autoImplicit false
namespace Dogma.Sale.Titles.Tests
open Signed

def article : Ticket := ⟨give,none,false⟩
def cash : Ticket := ⟨pay,some 84,false⟩
def swapA := {article with act:={give with time:=⟨2,2⟩}}
def swapC := {cash with act:={pay with time:=⟨2,1⟩}}
def sale : File := ⟨book,terms,Origin.both,84,10,20,[article,cash],⟨2,2⟩⟩
def before := {sale with cut:=⟨1,1⟩}
def during := {sale with cut:=⟨2,1⟩}
def startGoods : Outstanding.Request := ⟨7,3,⟨20,10,.doAct,.thing 6,1⟩⟩
def startMoney : Outstanding.Request := ⟨7,8,⟨10,20,.doAct,.money 1,5⟩⟩
def firstPrice := {during with log:=[swapC,swapA]}

theorem phases :
    answer before .successive = some ⟨some ⟨6,10,84,20⟩,some startGoods,some startMoney,[]⟩ ∧
    answer during .successive = some ⟨some ⟨6,20,84,20⟩,none,some startMoney,[article]⟩ ∧
    answer during .endpoints = some ⟨none,none,some startMoney,[article]⟩ ∧
    answer firstPrice .successive = some ⟨some ⟨6,10,84,10⟩,some startGoods,none,[swapC]⟩ ∧
    answer firstPrice .endpoints = some ⟨none,some startGoods,none,[swapC]⟩ ∧
    answer sale .successive = some ⟨some ⟨6,20,84,10⟩,none,none,[article,cash]⟩ ∧
    answer sale .endpoints = answer sale .successive := by
  repeat' first | apply And.intro | rfl

def forced := {cash with forced:=true}
def extra := {cash with act:={pay with uid:=4,time:=⟨2,3⟩}}
def wrong (p c : Nat) :=
  {cash with act:={pay with what:={pay.what with recipient:=p,object:=.money c}}}

theorem evidence :
    answer {sale with log:=[article,forced]} .endpoints =
      some ⟨some ⟨6,20,84,10⟩,none,none,[article,forced]⟩ ∧
    answer {sale with log:=[article,forced]} .endpoints ≠ answer sale .endpoints ∧
    inspect {sale with log:=[article,{cash with package:=some 85}]} = none ∧
    inspect {sale with cashOwner:=11} = none ∧
    inspect {sale with s:=seven} = none ∧
    inspect {sale with log:=[article,wrong 11 1]} = none ∧
    inspect {sale with log:=[article,wrong 10 2]} = none ∧
    inspect {sale with log:=[article,cash,cash]} = none ∧
    inspect {sale with log:=[article,cash,extra]} = inspect sale ∧
    inspect {sale with log:=[article,cash,extra],cut:=⟨2,3⟩} = none ∧
    inspect {sale with log:=[article,{cash with package:=none}]} = none := by
  repeat' first | apply And.intro | rfl | decide

end Dogma.Sale.Titles.Tests
