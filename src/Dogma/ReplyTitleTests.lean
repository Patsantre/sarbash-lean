import Dogma.ReplyTitle
import Dogma.SecondarySuretyTests
import Dogma.ReplyAmountTests
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
namespace Dogma.Secondary.Correspondence.Settlement.Tests
open Triangle
open Triangle.Tests (full money paidMain claim)
open Means.Instant.Test (item noOther)
open Personal.Transfer.SuretyOutcome.Tests (extra)
open Trials (reply)

def late : Payment :=
  let d := full.x.file
  {full with x:={full.x with file:={d with history:={d.history with
    answer:=some (reply 0 (some ⟨6,6⟩))}}}}
def ordinary (p : Payment) (w:=Clock.receipt) (es : List Answer:=[]) := effect .primary w p es
def amount (p : Payment) (w:=Clock.receipt) (es : List Answer:=[]) (n:=100) := balance .primary w p es n
def delayed := {late with before:=[paidMain 63],actual:=Triangle.Tests.money 45}
def portion (n : Nat) : Payment :=
  let d := item 0 noOther
  {full with x:=claim {d with relation:={d.relation with bound:=40,basis:=.security true}} 40, actual:=Triangle.Tests.money n}
def limit := {extra with i:={extra.i with totalPaymentLimit:=some 40}}
def security (p : Payment) (c:=limit) :=
  (convey c .primary .receipt p []).map fun y => (y.held,y.successor.units,y.successor.creditor,
    y.successor.key,y.successor.debtor)
def two := {full with x:=claim (item 0 noOther 0) 100}
def again := Correspondence.Tests.note 100

theorem sequence :
    ledger late 100=none ∧ consequence late=none ∧
    amount late=some ⟨100,0,0,100,100,0,0⟩ ∧
    ordinary late=some (.recourse (title late 100)) ∧ ordinary late .dispatch=none ∧
    ordinary full=consequence full ∧ amount full=ledger full 100 ∧
    ordinary two=none ∧ ordinary two .receipt [again]=some (.recourse (title two 100)) ∧
    ordinary two .receipt [{again with uid:=42}]=none ∧
    ordinary two .receipt [{again with what:={again.what with received:=some ⟨6,6⟩}}]=none ∧
    ordinary delayed=some (.recourse (title delayed 37)) ∧
    amount delayed=some ⟨100,0,63,45,37,0,8⟩ ∧
    amount delayed .receipt [] 70=some ⟨70,0,63,45,7,0,38⟩ ∧
    ordinary {late with before:=[paidMain 100]}=some .exhausted := by
  repeat' first | apply And.intro | rfl

theorem limited :
    Personal.Transfer.SuretyOutcome.subsidiary limit (portion 40)=none ∧
    ordinary (portion 40)=some (.security 40) ∧
    security (portion 40)=some (60,40,3,7,2) ∧
    security (portion 39)=some (61,39,3,7,2) ∧
    security (portion 50)=some (60,40,3,7,2) ∧
    amount (portion 50)=some ⟨100,0,0,50,40,60,10⟩ ∧
    security {portion 50 with before:=[paidMain 70]}=some (0,30,3,7,2) ∧
    security {portion 50 with before:=[paidMain 100]}=none ∧
    security (portion 40) extra=none ∧
    security (portion 40) {limit with original:={limit.original with deal:=18}}=none ∧
    security (portion 40) {limit with full:=.unknown}=none ∧
    security {portion 40 with actual:={Triangle.Tests.money 40 with what:={(Triangle.Tests.money 40).what with giver:=4}}}=none ∧
    security {portion 40 with actual:={Triangle.Tests.money 40 with what:={(Triangle.Tests.money 40).what with recipient:=2}}}=none ∧
    security {portion 40 with actual:={Triangle.Tests.money 40 with uid:=5}}=none ∧
    security {portion 40 with before:=[paidMain 60,paidMain 60]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Correspondence.Settlement.Tests
