import Dogma.JointStatutory
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace Dogma.Plural.JointDuty.Statutory.Tests
open Active.Trials (wire ask20)
def officer (m : Management) : Cause :=
  ⟨loss,m,⟨20,m.agent,⟨2,1⟩,none⟩,true,⟨3,2⟩,⟨4,1⟩,⟨5,2⟩⟩
def a := officer one
def b := officer other
def room (x : Cause) (t := Moment.mk 5 2) :=
  let d := damages loss t [a,x]
  let y := Passive.applyOne d (Passive.start d) ⟨91,17,⟨4,3⟩,⟨7,.paid 10 20 (.money 1) 40⟩⟩
  (Passive.demand d y.due [11] 60,Passive.demand d y.due [11] 61)

theorem acts :
    room b=(true,false) ∧ room a=(false,false) ∧
    room b ⟨5,1⟩=room a ∧ room {b with caseFile:={loss with source:=2}}=room a ∧
    room {b with office:={b.office with company:=21}}=room a ∧
    room {b with duties:=false}=room a ∧
    room {b with office:={b.office with untilAt:=some ⟨3,2⟩}}=room a ∧
    room {b with office:={b.office with untilAt:=some ⟨3,3⟩}}=room b ∧
    room {b with conduct:={other with badFaith:=false}}=room a ∧
    room {b with conduct:={other with causal:=false}}=room a := by decide

def rent : Rental := ⟨19,88,20,21,true⟩
def sale : Purchase := ⟨19,88,20,10,17⟩
def invoice : Remedy := ⟨tractor,sale,.quality,.yes⟩
def readAt (r : Remedy) (a := rent) (s := sale)
    (ls : List Active.Letter := [])
    (ps : List Active.Wire := [wire 9 21 40 10 5,wire 10 20 70 10 6]) :=
  (checkBuyers tractor a s r ⟨5,1⟩ ⟨10,7⟩ ⟨ls,ps⟩).map fun z => (z.due,z.excess)

theorem lease :
    readAt invoice=some (0,10) ∧ readAt invoice rent sale [] [wire 9 21 40 10 5]=some (60,0) ∧
    readAt invoice rent sale [ask20 4]=some (30,40) ∧
    readAt invoice rent sale [ask20 6]=none ∧
    readAt {invoice with buyerRight:=.unknown}=none ∧
    readAt {invoice with origin:=.other 91}=readAt invoice ∧
    readAt invoice {rent with deal:=18}=none ∧ readAt invoice {rent with thing:=89}=none ∧
    readAt invoice {rent with user:=22}=none ∧ readAt invoice {rent with financed:=false}=none ∧
    readAt {invoice with file:={tractor with source:=2}}=none ∧
    readAt {invoice with fromSale:={sale with seller:=11}}=none ∧
    readAt invoice rent {sale with buyer:=21}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.JointDuty.Statutory.Tests
