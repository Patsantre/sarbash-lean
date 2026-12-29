import Dogma.CessionBankStages
import Dogma.CessionPostingTests
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 6800000
namespace Dogma.Cession.Bank.Price.Test
open Bank.Tests (share booking remit tariff former)
open Mail.Trials (inbox x endDay)
open Cession.Trials (m)
def banks : Banks := ⟨m,1,2,14,14,18,110,120⟩
def localBank := {banks with now:=14}
def menu (n : Nat) : Rate := ⟨14,1,2,n,⟨1,0⟩,⟨11,0⟩⟩
def charge (n : Nat) := {tariff with charged:=n}
def file : Case := ⟨share,banks,remit,⟨51,⟨6,1⟩,menu 6,true,true⟩,false⟩
def company := {file with placement:={share with citizen:=false}}
def test (b : Banks) (p : Posting) (n : Nat) (a := menu 6) (i := remit) :=
  (itemized share b a i p (charge n) endDay .paragraph (inbox [x])).map
    fun z => (z.intended,z.postedTo,z.statement.map Mail.ReceiptLine.credited,z.expense.map Cost.Balance.openSum)
theorem examples :
    test localBank booking 2=some (some 6,6,some 40,some 0) ∧
    test banks booking 6=some (some 6,6,some 40,some 4) ∧
    test banks booking 2 (menu 2)=test localBank booking 2 ∧
    test banks booking 2=none ∧ test banks booking 6 {menu 6 with last:=⟨9,1⟩}=none ∧
    test banks former 2=some (some 6,3,some 0,some 0) ∧
    test banks booking 6 (menu 6) {remit with number:=110}=some (some 3,6,some 40,some 4) ∧
    test {banks with client:=3} booking 6=none ∧
    test banks {booking with received:=false} 6=none ∧
    test banks booking 6 {menu 6 with currency:=2}=none := by
  repeat' first | apply And.intro | rfl

def a : Item Delivery := ⟨53,17,⟨7,1⟩,⟨11,3,2,.money 1,4⟩⟩
def b : Item Delivery := ⟨54,17,⟨10,1⟩,⟨11,6,2,.money 1,2⟩⟩
def estimate (u : Case) (xs : History) (t : Moment := ⟨7,2⟩) (v := Cost.Reading.proposal) :=
  (anticipated u v t xs).map Cost.Balance.openSum
def actual (u : Case) (n : Nat) (xs : History) (v := Cost.Reading.proposal) :=
  (finish u v (menu n) booking (charge n) endDay xs (inbox [x])).map
    fun z => (z.1,z.2.offset,z.2.openSum,z.2.excess)
theorem single :
    estimate company []=some 4 ∧ estimate company [a,b] ⟨6,2⟩=some 4 ∧
    estimate company [a,b]=some 0 ∧ estimate company [] remit.ordered=none ∧
    estimate file [] ⟨7,2⟩ .paragraph=none ∧
    estimate {file with proposal:={file.proposal with significant:=false}} []=none ∧
    actual company 5 [a]=some (6,3,0,1) ∧ actual company 8 [a]=some (6,4,2,0) ∧
    actual company 8 [a,b]=some (6,6,0,0) ∧ actual company 8 [a,b] .paragraph=none ∧
    actual file 8 [a,b] .paragraph=some (6,6,0,0) ∧
    actual {file with special:=true} 8 [a,b] .paragraph=none ∧
    actual file 8 [a,{b with uid:=a.uid}]=none ∧ actual file 8 [a,{b with uid:=52}]=none ∧
    actual file 8 [a,{b with time:=booking.booked}]=none ∧
    actual file 8 [a,{b with what:={b.what with recipient:=6}}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Bank.Price.Test
