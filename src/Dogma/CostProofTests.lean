import Dogma.CostProofExact
import Dogma.RepairPayTests


set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 5000
namespace Dogma.Redress.Replacement.Repair.CostProof.Tests
open Repair.Actual (result u)
open Repair.Tests (own time)
open Rights.Tests (self ownCost block extra)
open Pay.Tests (wire)

def strict : Reading := ⟨.spent,.general,.strict⟩
def assessed := {strict with labor := .assessed}
def incurred := {strict with view := .binding}
def special := {strict with basis := .specific}

def file (rs : List Row) : File :=
  ⟨self.order,result own,.finishWork,u 3,u 6,.yes,rs⟩

def i : Item Billing.Invoice :=
  {ownCost.cost.invoice with what := {ownCost.cost.invoice.what with amount := 11}}
def j := {i with uid := 23, time := time 4, what := {i.what with key := 46,amount := 19}}
def a : Charge := ⟨45,60,11,0,block 0 11⟩
def b : Charge := ⟨46,62,19,5,block 11 19⟩
def p : Wire := ⟨21,Billing.Tests.wire 11 1 6⟩
def q : Wire := ⟨23,⟨42,8,u 2,⟨46,3,6,.money 1,19⟩⟩⟩



def build (doc := j) (last := q) (charge := b) (loss := extra) (first := p) :=
  file [.charge charge,.bill i,.loss loss,.wire first,.bill doc,.charge a,.wire last]
def twoBills := build
def extend (x : File) (rs : List Row) := {x with rows := x.rows ++ rs}
def next (rs : List Row) := extend twoBills rs
def due (n : Nat) := [(true,Pay.Result.mk n 0 0 n 0)]
def test (x : File) := answers strict x

theorem complete :
    verify strict twoBills = true ∧
    (twoBills.expenses .spent).map (fun e => (e.cost.claim,e.pieces.length)) =
      [(60,11),(62,14)] ∧
    test twoBills = due 60 ∧ answers incurred twoBills = due 60 ∧
    answers special twoBills = due 60 ∧
    test (file [.bill j,.charge b,.wire q,.bill i,.wire p,.charge a,.loss extra]) = due 60 ∧
    test (file []) = due 0 ∧ test (file [.loss extra]) = due 35 := by
  repeat' first | apply And.intro | rfl

def change (w : Wire) (v : Delivery) := {w with transfer := {w.transfer with what := v}}
def shifted := {j with what := {j.what with charged := 9}}
def altered (v : Delivery) := test (build j (change q v))
def wrong (v : Billing.Invoice) := test (build {j with what := v})
def lone := file [.bill i,.wire p,.charge a]

theorem reject :
    test (build shifted) = [] ∧
    test (build shifted (change q {q.transfer.what with giver := 9})) = [] ∧
    wrong {j.what with job := 7} = [] ∧ wrong {j.what with materials := false} = [] ∧
    wrong {j.what with binding := false} = [] ∧ wrong {j.what with causal := false} = [] ∧
    altered {q.transfer.what with giver := 9} = [] ∧
    altered {q.transfer.what with recipient := 2} = [] ∧
    altered {q.transfer.what with forKey := 45} = [] ∧
    altered {q.transfer.what with object := .money 2} = [] ∧
    altered {q.transfer.what with units := 20} = [] ∧
    test (build j {q with invoiceUid := i.uid}) = [] ∧
    test (build j {q with transfer := {q.transfer with uid := p.transfer.uid}}) = [] ∧
    test (build j {q with transfer := {q.transfer with uid := i.uid}}) = [] ∧
    test (build j q {b with claim := 60}) = [] ∧
    test (build j q {b with mapOfLoss := block 11 13}) = [] ∧
    test (build j q {b with mapOfLoss := 11 :: block 11 18}) = [] ∧
    test (next [.charge {b with claim := 99}]) = [] ∧
    test (extend lone [.charge b]) = [] ∧ test (extend lone [.bill j]) = [] ∧
    test (extend lone [.wire q]) = [] ∧ test (next [.loss extra]) = [] := by
  repeat' first | apply And.intro | rfl

def short (n : Nat) := build j (change q {q.transfer.what with units := n})
def outstanding := extend lone [.charge b,.bill j,.loss extra]
def splitWire (n : Nat) : Wire := ⟨23,⟨43,8,u n,⟨46,3,6,.money 1,12⟩⟩⟩
def splitPaid (n : Nat) := extend (short 7) [.wire (splitWire n)]
def unknown := {twoBills with liable := Evidence.unknown}

theorem money :
    test outstanding = due 46 ∧ answers incurred outstanding = due 60 ∧
    test (short 5) = due 46 ∧ test (short 6) = due 47 ∧
    test (short 18) = due 59 ∧ test (splitPaid 3) = due 60 ∧
    test (splitPaid 5) = [] ∧ test {splitPaid 5 with seen := u 4} = due 48 ∧
    test (build j q {b with necessary := 9}) = due 50 ∧
    test (build j q {b with saved := 25}) = due 46 ∧
    test unknown = [(false,⟨0,0,0,0,0⟩),(true,⟨60,0,0,60,0⟩)] ∧
    answers special unknown = [(false,⟨25,0,0,25,0⟩),(true,⟨60,0,0,60,0⟩)] ∧
    answers special {unknown with liable := .conflict} = [] := by
  repeat' first | apply And.intro | rfl

def resultBy (person : Person) :=
  {twoBills with finish := {twoBills.finish with what := {twoBills.finish.what with worker := person}}}
def original (c : Default) := {twoBills with order := {twoBills.order with c := c}}
def timed := {twoBills with order := {twoBills.order with rule := .text .both}}
def c := twoBills.order.c

theorem conditions :
    test (resultBy 3) = due 60 ∧ test (resultBy 5) = [] ∧
    test (original {c with complete := false}) = [] ∧
    test (original {c with history := [Repair.Tests.provided]}) = [] ∧
    test (original {c with history := [{Repair.Tests.provided with time := u 4}]}) = [] ∧
    test (original {c with q := {c.q with limits := [.contract]}}) = [] ∧
    test timed = [] ∧ test {timed with deadline := .beginWork} = due 60 ∧
    test (build j q b {extra with loss := {extra.loss with linked := false}}) = [] ∧
    test (build j q b {extra with loss := {extra.loss with victim := 9}}) = [] := by
  repeat' first | apply And.intro | rfl

def timeSpent : Labor := ⟨70,10,3,time 5,1,true,.unpaid 2 6 true,block 80 12⟩
def foregone := {timeSpent with id := 71,value := .missed 90 true ⟨17,5,0,0⟩}
def effort (l : Labor) := next [.labor l]

def third (n offset : Nat) :=
  let k := {i with uid := 24,time := time 5,what := {i.what with key := 47,amount := n}}
  next [.bill k,.charge ⟨47,63,n,0,block offset n⟩,
        .wire ⟨24,⟨43,8,u 3,⟨47,3,6,.money 1,n⟩⟩⟩]

theorem workValue :
    test (effort timeSpent) = due 60 ∧ answers assessed (effort timeSpent) = due 72 ∧
    answers assessed (effort {timeSpent with value := .unpaid 2 6 false}) = due 60 ∧
    test (third 12 80) = due 72 ∧
    test (effort foregone) = due 72 ∧ answers assessed (effort foregone) = due 72 ∧
    test (effort {foregone with value := .missed 90 false ⟨17,5,0,0⟩}) = due 60 ∧
    test (effort {foregone with value := .missed 90 true ⟨17,5,7,0⟩}) = due 65 ∧
    test (effort {foregone with caused := false}) = due 60 ∧
    test (effort {foregone with value := .missed 10 true ⟨17,5,0,0⟩}) = [] ∧
    test (effort {foregone with worker := 5}) = [] ∧
    test (effort {foregone with during := u 1}) = [] ∧
    answers assessed (next [.labor timeSpent,.labor foregone]) = due 72 ∧
    answers special {effort foregone with liable := .no} = [(false,⟨25,0,0,25,0⟩)] := by
  repeat' first | apply And.intro | rfl

def copy := {extra with loss := {extra.loss with id := 73}}
def overlap := build j q b {extra with pieces := block 20 35}
def refund (i k start n : Nat) := Row.refund (wire i k start n)
def pair (start : Nat) := next [refund 4 62 11 8,refund 5 62 start 8]
def across := extend overlap [refund 4 62 20 5,refund 5 61 20 8]

theorem duplicates :
    test (next [.loss copy]) = due 60 ∧
    test (next [.loss {copy with pieces := block 80 35}]) = due 95 ∧
    test (third 11 0) = due 60 ∧ test (third 11 80) = due 71 ∧
    test (build j q {b with mapOfLoss := block 6 19}) = due 55 ∧
    test overlap = due 55 ∧ gross strict overlap true = 60 ∧
    test (pair 17) = [(true,⟨60,16,14,46,2⟩)] ∧
    test (pair 11) = [(true,⟨60,16,8,52,8⟩)] ∧ test (pair 18) = [] ∧
    test (next [refund 4 62 11 7,refund 5 62 18 7]) = [(true,⟨60,14,14,46,0⟩)] ∧
    test (next [refund 4 60 0 11,refund 5 62 11 14,refund 6 61 45 35]) =
      [(true,⟨60,60,60,0,0⟩)] ∧ test (next [refund 4 60 11 8]) = [] ∧
    test (next [refund 4 46 11 8]) = [] ∧
    test (next [.refund {wire 4 62 11 8 with paid := {(wire 4 62 11 8).paid with uid := 42}}]) = [] := by
  repeat' first | apply And.intro | rfl


theorem falsify :
    gross strict across true = 60 ∧ test across = [(true,⟨55,13,8,47,5⟩)] ∧
    60 - 13 = (47 : Nat) ∧
    test (extend lone [refund 4 60 0 11,refund 5 60 0 1]) =
      [(true,⟨11,12,11,0,1⟩)] ∧ 11 - 12 = (0 : Nat) := by
  repeat' first | apply And.intro | rfl

def old := file [.bill ownCost.cost.invoice,.wire ⟨21,Billing.Tests.wire 30 1 6⟩,
  .charge ⟨45,60,65,5,block 0 30⟩,.loss extra]
def closed := extend old [refund 4 60 0 25,refund 5 61 45 35]

theorem originalFile :
    old.expenses .spent = [ownCost] ∧ old.slice strict (some ownCost) = self ∧
    test old = due 60 ∧ test old = Pay.answers .general self [] (u 6) ∧
    test closed = [(true,⟨60,60,60,0,0⟩)] ∧
    test closed = Pay.answers .general self [wire 4 60 0 25,Pay.Tests.b] (u 6) := by
  repeat' first | apply And.intro | rfl



def small := change p {p.transfer.what with units := 4}
def other := change q {q.transfer.what with units := 6}
def shiftedWire := change other {other.transfer.what with forKey := 45}
def selfInvoice := {j with what := {j.what with supplier := 3}}
def mirror := change q {q.transfer.what with recipient := 3}
def splitOnly := extend old [.wire q]

theorem adversary :
    test (build j other b extra small) = due 40 ∧
    test (build j shiftedWire b extra small) = [] ∧
    test (build selfInvoice mirror) = [] ∧
    test (file [.bill j,.charge b,.wire p,.wire q]) = [] ∧
    splitOnly.expenses .spent = [ownCost] ∧
    Pay.answers .general (splitOnly.slice strict (some ownCost)) [] (u 6) = due 60 ∧
    test splitOnly = [] ∧
    test (build j q b {extra with pieces := block 0 35}) = due 35 ∧
    test (next [.loss {copy with pieces := block 50 35}]) = due 65 := by
  repeat' first | apply And.intro | rfl

def direct (d : Bond) (ps : List (Item Delivery)) : Release.Postings.Money :=
  ⟨⟨d,[],[],false⟩,ps.map (fun e => ⟨e,[]⟩)⟩
def originalBooks : Postings.Triple.Books :=
  ⟨direct self.order.c.q.debt [],
    some (direct (Billing.owed ownCost.cost.invoice) ownCost.cost.payments),[],[]⟩
def firstBack := wire 4 60 0 25
def paidBooks := {originalBooks with
  refunds := [direct (Pay.debt self (material ownCost)) [firstBack.paid],
    direct (Pay.debt self (harm extra)) [Pay.Tests.b.paid]],
  details := [firstBack,Pay.Tests.b]}

theorem books :
    Postings.Triple.claim .author self originalBooks old.seen = old.slice strict (some ownCost) ∧
    Postings.Triple.review .general .author self originalBooks old.seen = test old ∧
    Postings.Triple.claim .author self paidBooks closed.seen = closed.slice strict (some ownCost) ∧
    paidBooks.details = closed.refunds ∧
    Postings.Triple.review .general .author self paidBooks closed.seen = test closed := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Repair.CostProof.Tests
