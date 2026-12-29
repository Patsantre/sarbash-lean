import Dogma.DueInterestProof
import Dogma.MovedAccrualTests
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 4500000
namespace Dogma.Cession.MovedAccrual.DueInterest.Tests
open Cession.Mail.Trials (inbox letter payAt)
open MovedAccrual.Tests (due late)

def stop : Moment := ⟨20,4⟩
def old : Hearing := ⟨⟨3,due,some stop,true,true,true⟩,⟨24,1⟩,⟨25,1⟩,true⟩
def loan (d : Moment := ⟨20,5⟩) (n := 90) : Loan :=
  let r := Cession.Trials.claim n
  let m : Move := ⟨71,17,7,2,3,6,d⟩
  { file:=⟨r,inbox [letter m 3 21 1],[],m,⟨3,6,true,true,n⟩,{},Votes.Trials.plain,[]⟩
    issued:=⟨1,1⟩
    relation:={bond:=r.b,debtor:=.household,creditor:=.commercialCompany,
               purpose:=.loan,contract:=.includeFee}
    rate:=⟨1,6⟩,price:={key:=11},security:={key:=12},liability:={key:=13}
    guarantor:=9,securedKey:=7,cap:=50,remedy:=.interest ⟨1,15⟩,attributable:=true }
def past := loan ⟨20,5⟩
def record (x : Loan) (h : Hearing) (t : Moment) (v := Reading.includingDue) :=
  (DueInterest.evaluate v x h t).map fun r =>
    let p := r.period
    let a := p.account
    (a.thenBase.total,p.useFee.units,p.sanction.units,p.cover.units,
      a.exempted.total,a.objection.former,a.objection.buyer,a.elapsed)
def partialPay (k : Nat) :=
  let x := loan ⟨19,1⟩
  let e : Item (InterestShare.Side × Delivery) := ⟨62,17,⟨20,k⟩,(.sold,⟨7,2,3,.money 1,30⟩)⟩
  {x with file:={x.file with later:=[e]}}

def sameTime (v) := (DueInterest.evaluate v (loan due) old due).map fun r =>
  (r.acquired.b.units,r.transfer.useFee.units,r.companions.map fun a => (a.term.key,a.amount))

theorem lastTimely :
    record past old due .afterDue = some (90,15,0,0,0,0,0,0) ∧
    record past old due = some (90,0,0,0,90,0,90,0) ∧
    record past old late = some (90,0,0,0,90,0,90,90) ∧
    record past old stop = some (90,15,6,50,0,0,0,90) ∧
    sameTime .includingDue = some (90,0,[(11,none),(12,none)]) ∧
    sameTime .afterDue = some (90,15,[(11,some 15),(12,none)]) := by
  repeat' first | apply And.intro | rfl

theorem grounds :
    record past {old with proved:=false} due = some (90,0,0,0,90,0,0,0) ∧
    record past {old with obstacle:={old.obstacle with ready:=false}} due =
      some (90,15,0,0,0,0,0,0) ∧
    record past {old with obstacle:={old.obstacle with start:=late}} due =
      some (90,15,0,0,0,0,0,0) ∧
    record past {old with obstacle:={old.obstacle with untilTime:=some due}} due =
      some (90,15,0,0,0,0,0,0) ∧
    record past {old with obstacle:={old.obstacle with against:=8}} due =
      some (90,15,0,0,0,0,0,0) := by
  repeat' first | apply And.intro | rfl


theorem payment :
    record (partialPay 0) old due = some (60,0,0,0,60,0,60,0) ∧
    record (partialPay 1) old due = some (60,0,0,0,60,0,60,0) ∧
    record (partialPay 2) old due = some (90,0,0,0,90,0,90,0) ∧
    record (loan due 91) old due = some (91,0,0,0,91,0,91,0) ∧
    record (loan due 91) old due .afterDue = none := by
  repeat' first | apply And.intro | rfl

open Redress.Delay
def block : Span := ⟨past.file.original.b,⟨0,90⟩,due,stop,true,false⟩
def cal : Calendar := ⟨past.file.original.b,due,[],[block]⟩
theorem allUnits {n : Nat} (m : n < 90) :
    Redress.ForcedUse.free .impossible cal n due = true ∧
    Boundary .includingDue past old due ∧
    ¬Barrier past old due := by
  have a : affects cal.debt n block = true := by
    change (true && true && decide (0 ≤ n ∧ n < 90) && true) = true
    simp [m]
  have p : openAt cal n due = true := by
    change (decide (n < 90) && true) = true
    simp [m]
  have k : Boundary .includingDue past old due := (boundary_iff ..).mp rfl
  exact ⟨(calendar cal block n due rfl a p).mp rfl,k,(timely k).1⟩

end Dogma.Cession.MovedAccrual.DueInterest.Tests
