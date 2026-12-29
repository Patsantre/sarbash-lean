import Dogma.OriginalReceiptOrder
import Dogma.OriginationPaperTests
import Dogma.PromiseCreditTests

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
namespace Dogma.Personal.OriginalReceipt.Tests
open Transfer Transfer.SuretyOutcome Papers
open Listing (Sheet Status Viewpoint)
open Listing.Tests (first second more mine all)
open Listing.Bundle.Tests (j prior packet left right box)
open Routes.Choice.Settled

def bond := Listing.Bundle.Tests.c
def limited := {bond with i := {bond.i with totalPaymentLimit := some 40}}
def paid (n : Nat) : Joint :=
  {j with previous := [], actual := (credit n).paid.delivery}
def excess := paid 41
def acquired : Result := ⟨60,{loan 7 40 with creditor := 2},limited.terms,⟨2,1⟩⟩
def mandate : Duty := ⟨1,2,loan 7 100,100,5,⟨2,1⟩,40,.quotation⟩
def missing := Status.remaining [first,second]
def answer (s : Status) (d := some mandate) : Option Report :=
  some ⟨acquired,⟨100,excess.actual,40⟩,1,d,s⟩


theorem reproduce :
    Listing.Bundle.read limited excess .quotation all [] = none ∧
    Listing.Bundle.read limited excess .quotation all [box] = none ∧
    Papers.convey .literal {(credit 41) with i := limited.i, paid := {(credit 41).paid with attributed := 40}}
      (items 100) ⟨40,0,0,0,0⟩ [] excess.cut =
      some acquired ∧
    read limited excess .quotation all [] = answer missing ∧
    read limited excess .quotation all [box] = answer (.remaining []) ∧
    read limited excess .quotation all [left] = answer (.remaining [second]) := by
  repeat' first | apply And.intro | rfl

def written : Promise.Cover :=
  ⟨limited.i,.document 11,[limited.original],[11],⟨1,0⟩,0⟩
def request : Routes.Choice.Packet :=
  ⟨⟨⟨limited.original,excess.birth,some ⟨1,1⟩⟩,limited.original,1,100,.principal⟩,
    ⟨1,1⟩,⟨2,0⟩,none,none⟩
def wire := {excess.actual with what := {excess.actual.what with forKey := 100}}
def docs : Order.Documents := ⟨.literal,[],.quotation,all,[]⟩

theorem sameReceipt :
    Credit.contractCase written request .uncovered .no limited.terms excess.cut wire =
      some [⟨.regular,some 40,wire,some ⟨acquired,1⟩⟩] ∧
    Single.process written request.debt limited.terms request.cut excess.cut wire =
      some (⟨⟨60,0⟩,0,1⟩,acquired) ∧
    Order.examine written request [] limited.terms excess.cut wire docs ⟨acquired,1⟩ =
      read limited excess .quotation all [] ∧
    Single.original (OriginalReceipt.record limited excess).payment.paid = wire ∧
    (OriginalReceipt.record limited excess).payment.paid.delivery = excess.actual ∧
    (OriginalReceipt.record limited excess).payment.paid.delivery.what.units = 41 ∧
    (OriginalReceipt.record limited excess).payment.paid.attributed = 40 := by
  repeat' first | apply And.intro | rfl

def totals (a : Joint) (c := limited) :=
  (read c a .quotation all []).map fun r =>
    (r.payment.delivery.what.units,r.payment.attributed,r.title.successor.units,r.title.held,r.excess)
def beforePay (n : Nat) := {prior with what := {prior.what with units := n}}

theorem bounds :
    totals (paid 39) = some (39,39,39,61,0) ∧ totals (paid 40) = some (40,40,40,60,0) ∧
    totals excess = some (41,40,40,60,1) ∧ totals (paid 101) = some (101,40,40,60,61) ∧
    totals (paid 101) bond = some (101,100,100,0,1) ∧
    totals {excess with previous := [beforePay 70]} = some (41,30,30,0,11) ∧
    totals {excess with previous := [beforePay 100]} = none ∧ totals (paid 0) = none ∧
    totals excess {limited with i := {limited.i with totalPaymentLimit := some 0}} = none ∧
    totals excess {limited with i := {limited.i with totalPaymentLimit := none, scope := .specified 7}} =
      some (41,41,41,59,0) := by
  repeat' first | apply And.intro | rfl

theorem refusals :
    totals {excess with complete := .unknown} = none ∧ totals {excess with payable := .no} = none ∧
    totals {excess with previous := [prior,prior]} = none ∧
    totals {excess with previous := [{prior with uid := 5}]} = none ∧
    totals {excess with actual := wire} = none ∧
    totals {excess with actual := {excess.actual with what := {excess.actual.what with giver := 0}}} = none ∧
    totals {excess with actual := {excess.actual with what := {excess.actual.what with object := .money 2}}} = none ∧
    totals excess {limited with enabled := .unknown} = none ∧
    totals excess {limited with full := .unknown} = none ∧
    totals excess {limited with i := {limited.i with covers := fun _ => false}} = none ∧
    totals excess {limited with i := {limited.i with route := .subsidiary}} = none := by
  repeat' first | apply And.intro | rfl

def inspect (es : List Listing.Bundle.Packet) (f := all) (a := excess) (c := limited) :=
  read c a .quotation f es

theorem timing :
    inspect [] all {excess with cut := ⟨2,0⟩} = none ∧
    inspect [] all {excess with cut := ⟨2,1⟩} = answer missing ∧
    inspect [{box with time := ⟨2,0⟩}] = answer missing ∧
    inspect [{box with time := ⟨2,1⟩}] = answer missing ∧
    inspect [{box with time := ⟨2,2⟩}] all {excess with cut := ⟨2,2⟩} = answer (.remaining []) ∧
    inspect [{box with time := ⟨5,2⟩}] = answer missing ∧
    inspect [{box with time := excess.cut}] = answer (.remaining []) := by
  repeat' first | apply And.intro | rfl

def one := answer (.remaining [second])
def replace (p : Sheet) := inspect [packet 1 [first,p]]

theorem substitutions :
    replace first = one ∧ replace {second with id := 12} = one ∧
    replace {second with edition := 2} = one ∧ replace {second with testifies := .receipt} = one ∧
    replace {second with debt := {second.debt with basis := .injury}} = one ∧
    replace {second with debt := {second.debt with source := 28}} = one ∧
    replace {second with debt := {second.debt with units := 40}} = one ∧
    replace {second with debt := {second.debt with units := 41}} = one ∧
    replace {second with debt := {second.debt with units := 60}} = one ∧
    inspect [left,{right with what := {right.what with giver := 0}}] = one ∧
    inspect [left,{right with what := {right.what with recipient := 3}}] = one ∧
    inspect [left,{right with what := {right.what with basis := 7}}] = one ∧
    inspect [left,{right with what := {right.what with receipt := 6}}] = one ∧
    inspect [left,{right with deal := 12}] = one ∧
    inspect [left,right] = answer (.remaining []) := by
  repeat' first | apply And.intro | rfl

theorem uncertain :
    inspect [] ⟨[],.yes⟩ = answer .openFacts ∧
    inspect [box] {all with complete := .unknown} = answer .openFacts ∧
    inspect [box] ⟨[first,first],.yes⟩ = answer .openFacts ∧
    inspect [box] ⟨[{first with debt := {first.debt with units := 40}}],.yes⟩ = answer .openFacts ∧
    inspect [{box with uid := 5}] = answer .openFacts ∧
    inspect [left,{right with time := left.time}] = answer .openFacts ∧
    inspect [left,{right with uid := left.uid}] = answer .openFacts ∧
    (read limited excess .exposition all [box]).map Report.papers = some (.remaining [more]) ∧
    (read limited excess .printed all [box]).map Report.papers = some (.remaining [mine]) := by
  repeat' first | apply And.intro | rfl

def variation (xs : List Exceptions.Clause) (p := Exceptions.Reading.literal) :=
  inspect [] all excess {limited with rules := xs, reading := p}

open Exceptions (pd kp)
theorem exceptions :
    variation [pd .documents] = answer .changed none ∧
    variation [kp .documents] = answer missing ∧
    variation [kp .documents] .interPartes = answer .changed none ∧
    variation [pd .documents] .interPartes = answer missing ∧
    variation [kp .documents] .exposition = answer .changed none ∧
    variation [{pd .documents with effective := .unknown}] = answer .openFacts none ∧
    variation [{pd .documents with target := 101}] = answer missing ∧
    variation [pd .documents,{pd .documents with suppress := false}] = answer .openFacts none ∧
    variation [pd .security] = answer missing ∧ variation [pd .title] = none := by
  repeat' first | apply And.intro | rfl


theorem noInvention :
    Due limited excess .quotation mandate ∧
    (∀ p, ¬ Given limited excess [] p) ∧
    ¬ Due limited {excess with cut := ⟨2,0⟩} .quotation mandate ∧
    ¬ Due {limited with rules := [pd .documents]} excess .quotation mandate := by
  refine ⟨(due_iff _ _ _ all [] _).mp ⟨_,reproduce.2.2.2.1,rfl⟩,
    by simp [Given],?_,?_⟩
  · intro g
    obtain ⟨r,h,_⟩ := (due_iff _ _ _ all [] _).mpr g
    rw [read,OriginalReceipt.before _ _ (by rfl)] at h
    cases h
  · intro g
    obtain ⟨r,h,d⟩ := (due_iff _ _ _ all [] _).mpr g
    change variation [pd .documents] = some r at h
    rw [exceptions.1] at h
    injection h with e
    subst r
    cases d

def scalar (act : Act) :=
  let b := OriginalReceipt.record limited excess
  Papers.deliver b.reading .forDebtor b.payment b.claim b.paid b.clauses b.cut .underlying act




theorem insufficient :
    scalar (send .underlying 40) = some (40,0) ∧
    scalar (send .underlying 41) = none ∧
    scalar {send .underlying 40 with when := ⟨2,0⟩} = some (40,40) ∧
    scalar {send .underlying 40 with when := ⟨2,1⟩} = some (40,40) ∧
    scalar {send .underlying 40 with when := ⟨2,2⟩} = some (40,0) ∧
    inspect [box] = answer (.remaining []) ∧
    inspect [packet 1 [first,first]] = answer (.remaining [second]) ∧
    inspect [box] ≠ inspect [packet 1 [first,first]] := by
  repeat' first | apply And.intro | rfl | decide



theorem cannotClip :
    (inspect [] all (paid 40)).map Report.title = (inspect []).map Report.title ∧
    (inspect [] all (paid 40)).map Report.duty = (inspect []).map Report.duty ∧
    (inspect [] all (paid 40)).map Report.payment ≠ (inspect []).map Report.payment ∧
    (inspect [] all (paid 40)).map Report.excess = some 0 ∧
    (inspect []).map Report.excess = some 1 := by
  repeat' first | apply And.intro | rfl | decide

theorem legacy :
    (read bond j .quotation all [box]).map projection = Listing.Bundle.read bond j .quotation all [box] ∧
    totals j bond = some (40,40,40,59,0) ∧
    (read bond {j with previous := [beforePay 70]} .quotation all [box]).map projection =
      Listing.Bundle.read bond {j with previous := [beforePay 70]} .quotation all [box] ∧
    (read limited (paid 40) .quotation all [left]).map projection =
      Listing.Bundle.read limited (paid 40) .quotation all [left] := by
  repeat' first | apply And.intro | rfl

namespace Purchase

def paid30 := Promise.PublicPrice.wire 30 8 1
def earlier30 := [paid30]
def oldRequest := Routes.Choice.Tests.ask 10
def call := Routes.Choice.Tests.call
def demand := {call with what := {call.what with amount := 40}}
def current : Routes.Choice.Packet :=
  {Order.balanceAt oldRequest earlier30 with
    prior := some ⟨demand,some Routes.Choice.Tests.answer⟩
    means := some ⟨3,oldRequest.cut,40,⟨10,0,0⟩⟩}
def terms := Routes.Choice.Settled.Tests.d
def money := Routes.Choice.Settled.Tests.order
def atTime : Moment := ⟨7,1⟩
def result20 : Result := ⟨20,{goodsPrice with creditor := 2,units := 20},terms,⟨6,6⟩⟩
def before (k : Routes.Choice.Packet) :=
  Credit.orderCase purchase 41 k .uncovered .no terms atTime (money 20)
def run (ps : List Order.Money) (k := current) (mode := Evidence.no) (e := money 20) :=
  Order.orderCase purchase 41 k ps .uncovered mode terms atTime e

theorem price :
    goodsPrice.units = 70 ∧ current.debt.due = 40 ∧ current.debt.principal = goodsPrice ∧
    current.debt.file.debt = goodsPrice ∧ paid30.time.earlier demand.time = true ∧
    Promise.PublicPrice.test earlier30 = some (some ⟨1,2,41,7,.money 1,40⟩) ∧
    before current = none ∧
    Credit.orderCase purchase 41 current .uncovered .yes terms atTime (money 20) = none ∧
    (before oldRequest).map (List.map Credit.Tests.showCase) =
      some [(.regular,some 70,20,some (50,20,2,0))] ∧
    run earlier30 = some [⟨.regular,some 40,money 20,some ⟨result20,0⟩⟩] ∧
    run earlier30 current .yes = some [⟨.statute,some 20,money 20,some ⟨result20,0⟩⟩] ∧
    run [] oldRequest = before oldRequest := by
  repeat' first | apply And.intro | rfl

def original : Sheet := ⟨10,1,goodsPrice,.main⟩
def secondPage : Sheet := {original with id := 11}
def hand : Listing.Bundle.Packet := ⟨21,11,⟨6,7⟩,⟨1,2,41,10,[original,secondPage]⟩⟩
def file : Order.Documents := ⟨.literal,[],.quotation,⟨[original,secondPage],.yes⟩,[]⟩
def due : Duty := ⟨1,2,goodsPrice,41,10,⟨6,6⟩,20,.quotation⟩
def receipt20 : Cession.Receipt := ⟨41,⟨10,11,⟨6,6⟩,⟨7,2,1,.money 1,20⟩⟩,20⟩
def report20 (s : Status) (d := some due) : Report := ⟨result20,receipt20,0,d,s⟩
def review (es : List Listing.Bundle.Packet) (t := atTime) (data := file)
    (mode := Evidence.no) (e := money 20) :=
  Order.review purchase 41 current earlier30 .uncovered mode terms t e {data with events := es}
def regular (s : Status) (d := some due) :=
  some [Order.Row.mk .regular (some 40) (money 20) (some (report20 s d))]
def pending := regular (.remaining [original,secondPage])
def complete := regular (.remaining [])

theorem documents :
    Single.original receipt20 = money 20 ∧ review [] = pending ∧
    review [] ⟨6,5⟩ = none ∧ review [] ⟨6,6⟩ = pending ∧
    review [{hand with time := ⟨6,5⟩}] = pending ∧
    review [{hand with time := ⟨6,6⟩}] = pending ∧
    review [hand] ⟨6,6⟩ = pending ∧ review [hand] ⟨6,7⟩ = complete ∧
    review [hand] = complete ∧
    review [] atTime file .yes =
      some [⟨.statute,some 20,money 20,some (report20 (.remaining [original,secondPage]))⟩] ∧
    review [hand] atTime file .yes =
      some [⟨.statute,some 20,money 20,some (report20 (.remaining []))⟩] := by
  repeat' first | apply And.intro | rfl

def switched (q : Sheet) := {hand with what := {hand.what with contents := [original,q]}}
def oneLeft := regular (.remaining [secondPage])
def altered (u : Nat) := {secondPage with debt := {goodsPrice with units := u}}
def unclear := regular .openFacts



theorem wrongSheet :
    review [switched (altered 40)] = oneLeft ∧ review [switched (altered 20)] = oneLeft ∧
    review [switched (altered 70)] = complete ∧
    review [switched {secondPage with debt := {goodsPrice with source := 27}}] = oneLeft ∧
    review [switched {secondPage with debt := {goodsPrice with basis := .injury}}] = oneLeft ∧
    review [switched {secondPage with edition := 2}] = oneLeft ∧
    review [switched original] = oneLeft ∧
    review [hand] atTime {file with file := ⟨[original,altered 40],.yes⟩} = unclear ∧
    review [{hand with what := {hand.what with receipt := 8}}] = pending ∧
    review [{hand with what := {hand.what with basis := 7}}] = pending ∧
    review [{hand with uid := 71}] = unclear ∧ review [{hand with uid := 3}] = unclear ∧
    review [{hand with uid := 5}] = unclear ∧ review [{hand with uid := 8}] = unclear ∧
    review [{hand with uid := 10}] = unclear := by
  repeat' first | apply And.intro | rfl

def changeAmount (n : Nat) := {current with debt := {current.debt with due := n}}
def cut30 (uid : Key) := run [{paid30 with uid := uid}]

theorem wrongHistory :
    run [] = none ∧ run earlier30 (changeAmount 70) = none ∧
    run earlier30 (changeAmount 39) = none ∧ run earlier30 (changeAmount 41) = none ∧
    run [paid30,paid30] = none ∧
    run [{paid30 with time := demand.time}] = none ∧
    run [{paid30 with time := ⟨3,3⟩}] = none ∧
    run [{paid30 with time := goods.concluded}] = none ∧
    run [{paid30 with deal := 12}] = none ∧
    run [{paid30 with what := {paid30.what with forKey := 41}}] = none ∧
    cut30 71 = none ∧ cut30 10 = none ∧ cut30 3 = none ∧ cut30 5 = none ∧
    run earlier30 current .no {money 20 with uid := 71} = none ∧
    run earlier30 current .no {money 20 with uid := 5} =
      some [⟨.regular,some 40,{money 20 with uid := 5},none⟩] ∧
    run earlier30 {current with prior := oldRequest.prior} .yes =
      some [⟨.statute,none,money 20,none⟩] ∧
    run earlier30 {current with means := oldRequest.means} .yes =
      some [⟨.statute,none,money 20,none⟩] := by
  repeat' first | apply And.intro | rfl

def figures (x : Order.Row) :=
  (x.source,x.bound,x.document.what.units,x.answer.map fun r =>
    (r.payment.delivery.what.units,r.payment.attributed,r.title.held,r.excess,r.duty.map Duty.amount))
def branches (x : Nat) := (review [] atTime file .unknown (money x)).map (List.map figures)

theorem alternatives :
    branches 21 = some [(.regular,some 40,21,some (21,21,19,0,some 21)),
      (.statute,some 20,21,some (21,20,20,1,some 20))] ∧
    branches 41 = some [(.regular,some 40,41,some (41,40,0,1,some 40)),
      (.statute,some 20,41,some (41,20,20,21,some 20))] ∧
    review [] atTime {file with clauses := [⟨41,.contract 2 0,.documents,true,.yes⟩]} =
      regular .changed none ∧
    review [] atTime {file with clauses := [⟨41,.contract 2 0,.documents,true,.unknown⟩]} =
      regular .openFacts none ∧
    review [] atTime {file with clauses := [⟨41,.contract 2 0,.title,true,.yes⟩]} =
      some [⟨.regular,some 40,money 20,none⟩] := by
  repeat' first | apply And.intro | rfl

end Purchase
end Dogma.Personal.OriginalReceipt.Tests
