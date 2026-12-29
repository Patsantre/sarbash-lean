import Dogma.WindupSurety
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Dogma.Windup.Tests
open Mortal.Tests (day small loan)
def cut := day 16
def registration (p : Person) : Entry := ⟨55,p,⟨12,2⟩,.liquidation,.yes,day 14,.unknown⟩
def paid (n : Nat) := small 1 n (day 4) 2 3
def debtor : Book := ⟨loan 10,registration 2,[paid 3]⟩
def creditor : Book := ⟨loan 10,registration 3,[paid 3]⟩
def enough := {debtor with settled:=[paid 10]}
def order : Mandate := ⟨.statute,day 5,55,2,8,3,17,7,true⟩
def deed (t : Moment) (n : Nat) : Cession.Event :=
  ⟨⟨67,17,7,2,3,6,t⟩,.agreement ⟨3,6,true,true,n⟩,some (day 15)⟩
def ceded (t : Moment) (n : Nat) :=
  Data.transferred (Cession.Trials.claim 10) (deed t n) true
def result (q : Book) (v : Data) :=
  (decideCase q cut cut v).map fun z => (z.status,continuing z,z.ended)

theorem case3826 :
    result enough (.noException .debtor .yes)=some (.settled,0,0) ∧
    result debtor (.noException .debtor .yes)=some (.ceased,0,7) ∧
    result creditor (.noException .creditor .yes)=some (.ceased,0,7) ∧
    result debtor (.reassigned order)=some (.reassigned,7,0) ∧
    result debtor (.reassigned {order with basis:=.legalAct})=some (.reassigned,7,0) ∧
    result debtor (.reassigned {order with basis:=.agreement})=none ∧
    result debtor (.reassigned {order with registry:=56})=none ∧
    result debtor (.reassigned {order with successor:=3})=none ∧
    result debtor (.reassigned {order with successor:=2})=none ∧
    result debtor (.reassigned {order with operative:=false})=none ∧
    result debtor (.noException .debtor .unknown)=none ∧
    result creditor (.noException .debtor .yes)=none ∧
    result creditor (ceded (day 7) 7)=some (.transferred,7,0) ∧
    result creditor (ceded ⟨12,1⟩ 4)=some (.transferred,4,3) ∧
    result creditor (ceded ⟨12,2⟩ 4)=none ∧ result creditor (ceded ⟨12,3⟩ 4)=none ∧
    result creditor (ceded (day 3) 7)=none ∧ result debtor (ceded (day 7) 4)=none := by
  repeat' first | apply And.intro | rfl

def transfer (d : Nat) := Property.mk 14 ⟨2,17,day d,⟨88,2,6,.money 1,4⟩⟩ [6,7]
theorem orderOfPayments :
    asset enough (transfer 7) 1=true ∧ asset enough (transfer 4) 1=false ∧
    asset enough (transfer 3) 1=false ∧ asset enough (transfer 13) 1=false ∧
    asset debtor (transfer 7) 1=false ∧ asset enough {transfer 7 with cash:=13} 1=false ∧
    asset enough {transfer 7 with shareholders:=[7,8]} 1=false ∧
    writeOff debtor .debtor (day 12) cut .yes=none ∧
    writeOff debtor .debtor ⟨12,2⟩ (day 13) .yes=none ∧
    writeOff debtor .debtor ⟨12,2⟩ (day 14) .yes=some 7 ∧
    atClose debtor=⟨3,7,0⟩ := by
  repeat' first | apply And.intro | rfl

def earlyTransfer (b : Cession.Basis) :=
  result creditor (.transferred (Cession.Trials.claim 10) {deed (day 7) 7 with cause:=b} true)

theorem falseGround :
    asset {enough with entry:={enough.entry with kind:=.reorganization}} (transfer 7) 1=false ∧
    asset {enough with entry:={enough.entry with proof:=.no}} (transfer 7) 1=false ∧
    asset {enough with entry:={enough.entry with proof:=.unknown}} (transfer 7) 1=false ∧
    asset {enough with entry:={enough.entry with kind:=.removal,ordinary:=.yes}} (transfer 7) 1=false ∧
    earlyTransfer (.inheritance 6 true)=none ∧
    earlyTransfer (.reorganization 6 true 7)=none ∧
    earlyTransfer (deed (day 7) 7).cause=some (.transferred,7,0) := by
  repeat' first | apply And.intro | rfl

def backing : Security.Coverage :=
  ⟨debtor,7,⟨7,23,3,6,day 1,day 15,day 2,10⟩,1⟩
def petition (n : Nat) : Personal.End.Demand := ⟨7,23,3,6,⟨12,n⟩,.court,0,8⟩
def held (xs : List Personal.End.Demand) (v : Personal.End.Reading := {}) :=
  Security.covered v backing xs cut cut
def late := {petition 1 with route:=.informalDemand}
theorem petition160 :
    held []=0 ∧ held [petition 1]=5 ∧ held [petition 2]=0 ∧ held [petition 3]=0 ∧
    held [petition 2] {concurrentFirst:=true}=5 ∧ held [late]=0 ∧ held [late] {letter:=true}=5 ∧
    held [petition 1,petition 1]=5 ∧ held [{petition 1 with source:=4}]=0 ∧
    held [{petition 1 with target:=7}]=0 ∧ held [{petition 1 with warranty:=7}]=0 ∧
    held [{petition 1 with lo:=7,hi:=9},petition 1]=6 ∧
    Security.covered {} {backing with book:=enough} [petition 1] cut cut=0 := by
  repeat' first | apply And.intro | rfl

def fund : Fund.Plan :=
  ⟨⟨loan 12,{registration 2 with when:=day 12},[]⟩,order,80,1,60,63,4⟩
def capital (n : Nat) : Item Delivery := ⟨1,17,day 11,⟨80,2,8,.money 1,n⟩⟩
def received (n d : Nat) := small 2 n (day d) 8 3
def account (d : Nat) (xs : List (Item Delivery)) := Fund.run fund (day d) cut xs

theorem capitalized :
    account 12 [capital 12]=some ⟨12,0,0,0,12⟩ ∧
    account 13 [capital 12]=some ⟨12,0,0,4,8⟩ ∧
    account 13 [capital 12,received 2 13]=some ⟨12,0,2,2,8⟩ ∧
    account 15 [capital 6,received 2 13]=some ⟨6,6,2,10,0⟩ ∧
    account 16 []=some ⟨0,12,0,12,0⟩ ∧
    account 16 [capital 12,received 5 13]=none ∧
    account 16 [capital 12,received 12 15]=some ⟨12,0,12,0,0⟩ ∧
    account 16 [capital 12,small 2 2 (day 14) 2 3]=none ∧
    account 16 [capital 12,{received 2 14 with uid:=1}]=none ∧
    account 14 [{capital 12 with time:=day 4}]=none ∧
    account 14 [{capital 12 with time:=day 13}]=none ∧
    Fund.run {fund with law:={order with operative:=false}} cut cut [capital 12]=none ∧
    Fund.run {fund with limitAge:=62} cut cut [capital 12]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Tests
