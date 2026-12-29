import Dogma.StayCircuit
import Dogma.PromiseTitleTests
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000
namespace Dogma.Personal.Stop.Circuit.Tests
open Promise.Window (names)
open Transfer.Single.Tests (cash rates atStart debt)
def principal : Offset.Claim := {b:=loan 7 70,term:=.on rates.due}
def reverse : Offset.Claim :=
  {b:={loan 8 70 with deal:=12,debtor:=1,creditor:=0},term:=.on rates.due}
def linked : Offset.Pair := ⟨reverse,principal,⟨4,12,atStart,⟨1,0,7,8,70,none⟩⟩,none⟩
def applyNow := {linked with notice:={linked.notice with what:={linked.notice.what with received:=some atStart}}}
def exampleOf (a b : Nat) : Trade :=
  ⟨linked,atStart,⟨3,5⟩,rates,cash 70,⟨6,12,⟨3,4⟩,⟨8,1,0,.money 1,a⟩⟩,
    ⟨7,11,⟨3,5⟩,⟨7,0,2,.money 1,b⟩⟩⟩
def figures (m : Trade) := (run names debt m).map fun x =>
  (x.1.used,x.1.stay.withheld,x.2.1.successor.units,x.2.2)
def interrupted := exampleOf 55 40
theorem contrast :
    figures (exampleOf 70 70)=some (0,70,70,0,0,0) ∧
    figures interrupted=some (0,70,70,15,15,30) ∧
    figures (exampleOf 70 40)=some (0,70,70,0,30,30) ∧
    figures (exampleOf 55 55)=some (0,70,70,15,0,15) ∧
    figures (exampleOf 40 55)=none ∧
    before names debt {interrupted with loans:=applyNow}=some ⟨70,0,⟨0,0,0,false⟩⟩ ∧
    figures {interrupted with loans:=applyNow}=none := by
  repeat' first | apply And.intro | rfl

theorem attribution :
    figures {interrupted with first:=cash 69}=none ∧
    figures {interrupted with second:={interrupted.second with deal:=11}}=none ∧
    figures {interrupted with second:={interrupted.second with uid:=7}}=none ∧
    figures {interrupted with second:={interrupted.second with time:=⟨3,3⟩}}=none ∧
    figures {interrupted with third:={interrupted.third with what:={interrupted.third.what with recipient:=1}}}=none ∧
    figures {interrupted with loans:={linked with passive:={reverse with bars:=[.agreement]}}}=none := by
  repeat' first | apply And.intro | rfl
def letter (time : Moment) (sender:=1) (amount:=70) :=
  let p := {linked with notice:={linked.notice with
    what:={linked.notice.what with received:=some time,fromParty:=sender,amount:=amount}}}
  {interrupted with loans:=p}
theorem cut :
    figures (letter ⟨3,6⟩)=some (0,70,70,15,15,30) ∧
    figures (letter ⟨3,2⟩ 9)=some (0,70,70,15,15,30) ∧
    figures (letter ⟨3,2⟩)=none ∧ figures (letter ⟨3,2⟩ 1 1)=none ∧
    figures (letter ⟨3,5⟩)=none ∧
    figures {letter ⟨3,6⟩ with cut:=⟨3,6⟩}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Stop.Circuit.Tests
