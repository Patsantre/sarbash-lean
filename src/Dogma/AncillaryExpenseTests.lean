import Dogma.AncillaryExpenseRights
import Dogma.SecondaryReviewFacts
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

namespace Dogma.AncillaryExpense
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Repeat.Immediate.SeriesLink.Inbox
open Bases (Frame Cell)
open Bundle (Rated)

set_option maxHeartbeats 18000000
set_option maxRecDepth 32000

namespace Tests
open Bases.SecondLook.Trials (build pay debit demand back msg packet askQ one reg regIDs)

def quiet := packet []
def both := askQ (ids := [20,25])
def change (n k : Nat) := [pay 10 2 1 100,pay 20 4 1 n,pay 25 4 1 k]
def three := change 100 1
def extra := build three
def run (i : Integrated.Request) (q := both) (s := quiet) (v := Bases.Reading.separate) :=
  review v i s q

def why (r : Report) := r.previous.2.map fun a => (a.sheet.stamp,a.problems,
  a.acceptable.length,a.situations.map fun t => t.2.map List.length)
def status (r : Report) := r.supplement.map fun a =>
  a.2.map fun b => (b.1.core.map Pair.Cost.source,b.1.last.source,b.2.length)
def amounts (r : Report) := r.demands.map fun a => a.2.map fun c =>
  (c.source,c.path,c.holder,c.debtor,c.limit,c.recovered,c.due)
def docket (r : Report) := r.results.map fun a => (a.finding.common,
  a.finding.course.map fun x =>
    (x.history.e.second.id,x.history.e.act,x.history.filedFully,x.history.pick r.question.plan.election,
     x.history.cash.fromCreditor,x.history.cash.fromDebtor,x.history.returned,x.consequence))
def ways (r : Report) := r.results.map fun a => a.finding.common

def openBoth := [Path.refund,Path.repeatRegress]
def k := (20,Path.refund,4,1,100,0,100)
def d := (20,Path.repeatRegress,4,2,100,0,100)
def halfOpen := build (change 99 2)
def earlier := build (change 1 100)
def tied := build (three ++ [pay 40 1 4 1]) [debit 40 25 .refund]
def partPaid := build (three ++ [pay 40 2 4 40]) [debit 40] [demand 100]
def paidK := build (three ++ [pay 40 1 4 40]) [debit 40 20 .refund]
def done := build (three ++ reg) regIDs [demand 100] [back 35]
def letter := packet [⟨10,17,2,4,⟨⟨1,11⟩,.yes⟩,none⟩]
def twice := askQ (ids := [20,23,25])
def parts := [pay 10 2 1 100,pay 20 4 1 40,pay 23 4 1 60,pay 25 4 1 1]
def divided := build (parts ++ [pay 40 1 4 10,pay 50 2 4 15])
  [debit 40 20 .refund,debit 50 23]


def dispatched := askQ (tr := .dispatch) (ids := [20,25])
def unaware := askQ (test := .unaware) (ids := [20,25])
def filed := askQ .filing1239 (ids := [20,25])
def onlyDoc := build three [] [demand 100]
def conditional := build (three ++ reg) regIDs [demand 100] (a:=some false)
def noticeUnknown := build three (told:=none)
def conflict :=
  let awareness := fun j : Nat => some (⟨1,0,⟨some false,some (j == 20)⟩⟩ : E.Dated Awareness)
  {extra with base := {extra.base with awareness := awareness}}
def contradictory := packet [msg 11 16 .no,msg 12 18 .yes]
def badPlan := build ([pay 5 4 1 7] ++ three ++ reg ++ [pay 58 2 4 7])
  (regIDs ++ [debit 58 5 .suretyRight]) [demand 100] [] (some false)
  (principal:=107) (security:=some false)
def atLimit := build [pay 10 2 1 101,pay 20 4 1 100,pay 25 4 1 1] (principal:=101)
def double := build (three ++ [pay 40 1 4 40,pay 50 2 4 60]) [debit 40 20 .refund,debit 50]
def real (r : Report) := r.supplement.map fun a => a.1.book.history.map Event.id
def old (r : Report) := r.previous.2.map fun a => a.acceptable.map fun u => u.2.common
def left (r : Report) := r.results.map fun a => a.finding.course.map fun x =>
  (x.history.e.claim.limit,x.history.actual.paid,x.history.e.claim.limit - x.history.actual.paid)
def checked (r : Report) := r.supplement.map fun a => a.1.stamp
def filedBy (r : Report) := r.supplement.map fun a =>
  a.1.book.documents.map Integrated.Entry.document
def fact (r : Report) := r.results.map fun a => (a.side.delivered,
  a.finding.course.map fun x => (x.facts.delivered,x.facts.otherKnowledge))


def toK : Ledger.Claim := ⟨20,.refund,4,1,100,0⟩
def toD : Ledger.Claim := ⟨20,.repeatRegress,4,2,100,0⟩
def k40 : Ledger.Claim := {toK with limit:=40}
def k60 : Ledger.Claim := {toK with source:=23,limit:=60}
def d60 : Ledger.Claim := {toD with source:=23,limit:=60}
def joint := {twice with unit:=.together}



theorem allSources :
    old (run (build one) askQ) = some [openBoth] ∧
    why (run extra askQ) = some (.certified,[],0,[.error (.need [20,25])]) ∧
    why (run extra) = some (.certified,[],0,[.error (.unreadable 25 .notRepeat)]) ∧
    old (run (build [pay 10 2 1 99,pay 20 4 1 100]) askQ) = none ∧
    old (run (build [pay 10 4 1 100,pay 20 2 1 100]) askQ) = none ∧
    old (run (build [pay 10 2 1 100,pay 20 4 1 99] (cover:=98)) askQ) = some [] := by
  repeat' first | apply And.intro | rfl

theorem fullRecord :
    real (run extra) = some [1,2,10,20,25] ∧
    (run extra).sources = some [(20,.eligible (pay 20 4 1 100) toD),
      (25,.ineligible (pay 25 4 1 1) .outsideScope)] ∧
    ((run extra).supplement.map fun a => FilingReview.basis a.1.book.answer.principal 99)
      = some .missing ∧
    status (run extra askQ) = some (.error (.need [20,25])) ∧
    (run extra askQ).assess [toK] = none ∧
    status (run extra) = some (.ok ([20],25,1)) ∧
    docket (run extra) = [(openBoth,[(20,.unknown,false,none,0,0,0,.regular .unchosen)])] ∧
    left (run extra) = [[(100,0,100)]] := by
  repeat' first | apply And.intro | rfl

theorem choice :
    amounts (run extra) = [[k,d]] ∧ amounts (run extra both quiet .shared) = [[k,d]] ∧
    (run extra).assess [toK] = some .yes ∧ (run extra).assess [toD] = some .yes ∧
    (run extra).assess [toK,toD] = some .no ∧ (run extra).assess [toK,toK] = some .no ∧
    (run extra).assess [{toK with debtor:=2}] = some .no ∧
    (run extra).assess [{toD with holder:=2,debtor:=1}] = some .no ∧
    (run extra).assess [{toD with limit:=101}] = some .no ∧
    (run extra).assess [{toD with source:=25,limit:=1}] = some .no := by
  repeat' first | apply And.intro | rfl



theorem cannotDrop :
    why (run halfOpen) = why (run extra) ∧
    status (run halfOpen) = some (.error (.boundary 99 100)) ∧
    (run halfOpen).assess [{toK with limit:=99}] = none ∧
    status (run earlier) = some (.error (.boundary 1 100)) ∧
    status (run extra {both with costs:=both.costs.reverse}) = some (.error (.need [20,25])) ∧
    status (run extra (askQ (ids:=[20,20]))) = some (.error (.need [20,25])) ∧
    status (run (build (three ++ [pay 30 4 1 1])) (askQ (ids:=[20,25,30]))) =
      some (.error (.boundary 101 100)) ∧
    real (run tied) = some [1,2,10,20,25,40] ∧
    status (run tied) = some (.error (.linked 25)) ∧ (run tied).assess [toD] = none ∧
    old (run atLimit) = some [openBoth] ∧ (run atLimit).results = [] := by
  repeat' first | apply And.intro | rfl

theorem incomplete :
    status (run (build [pay 10 2 1 99,pay 20 4 1 100,pay 25 4 1 1])) = none ∧
    status (run (build [pay 10 4 1 100,pay 20 2 1 100,pay 25 4 1 1])) = none ∧
    status (run extra both (packet [msg 11 25 .yes])) = none ∧
    (run extra both {quiet with delivered:=⟨.yes,.unknown⟩}).assess [toD] = none ∧
    (run extra both contradictory).assess [toD] = none ∧
    status (run conflict) = some (.ok ([20],25,0)) ∧
    (run conflict).assess [toK] = none := by
  repeat' first | apply And.intro | rfl

theorem notices :
    ways (run extra dispatched letter) = [[]] ∧
    ways (run extra both letter) = [openBoth] ∧
    (run extra dispatched letter).assess [toD] = some .no ∧
    (run extra both letter).assess [toD] = some .yes ∧
    fact (run noticeUnknown both (packet [msg 11 22 .no])) = [(true,[(false,false)])] ∧
    ways (run noticeUnknown unaware (packet [msg 11 19 .no])) = [[.refund]] ∧
    ways (run noticeUnknown both (packet [msg 11 19 .unknown])) = [openBoth,[]] ∧
    (run (build three (knows:=none)) unaware).assess [toD] = some .unknown ∧
    (run (build three (knows:=none)) unaware).assess [toK] = some .yes ∧
    (run (build three (knows:=some true)) unaware).assess [toD] = some .no ∧
    (run (build three (knows:=some true))).assess [toD] = some .yes := by
  repeat' first | apply And.intro | rfl

theorem grounds :
    ways (run (build three (a:=none))) = [[.repeatRegress],openBoth] ∧
    ways (run (build three (a:=none)) both quiet .shared) = [[],openBoth] ∧
    (run (build three (a:=none))).assess [toK] = some .unknown ∧
    (run (build three (a:=some false))).assess [toK] = some .no ∧
    ways (run (build three (b:=none))) = [openBoth,openBoth] ∧
    (run (build three (b:=none))).assess [toD] = some .yes ∧
    checked (run conditional) = some (.conditional 40 .excluded) ∧
    (run conditional).previous.1.1 =
      .error (.history (.primary (.recovery 40 (.condition .excluded)))) ∧
    docket (run conditional) = [([.repeatRegress],[(20,.yes,true,
      some .repeatRegress,0,100,0,.retention)])] := by
  repeat' first | apply And.intro | rfl

theorem money :
    filedBy (run onlyDoc) = some [demand 100] ∧
    docket (run onlyDoc) = [([.repeatRegress],[(20,.yes,true,some .repeatRegress,
      0,0,0,.regular .pending)])] ∧
    docket (run onlyDoc filed) = [([.repeatRegress],[(20,.yes,true,some .repeatRegress,
      0,0,0,.regular (.due 2 1 100 100))])] ∧
    amounts (run onlyDoc) = [[d]] ∧
    docket (run partPaid) = [([.repeatRegress],[(20,.yes,true,some .repeatRegress,
      0,40,0,.regular (.partialReceipt 40 100))])] ∧
    amounts (run partPaid) = [[(20,.repeatRegress,4,2,100,40,60)]] ∧
    amounts (run paidK) = [[(20,.refund,4,1,100,40,60)]] ∧
    status (run double) = none ∧
    real (run done) = some [1,2,10,20,25,40,50,70] ∧
    docket (run done) = [([.repeatRegress],[(20,.yes,true,some .repeatRegress,
      0,100,35,.regular (.due 2 1 100 65))])] ∧
    amounts (run done) = [[]] := by
  repeat' first | apply And.intro | rfl

theorem several :
    (run (build parts) twice).assess [k40,d60] = some .yes ∧
    (run (build parts) joint).assess [k40,k60] = some .yes ∧
    (run (build parts) joint).assess [k40,d60] = some .no ∧
    (run (build parts) both).assess [k40] = none ∧
    amounts (run divided twice) = [[(20,.refund,4,1,40,10,30),(23,.repeatRegress,4,2,60,15,45)]] ∧
    (run divided joint).assess [k40,k60] = none ∧
    why (run badPlan) = some (.conditional 40 .excluded,[⟨58,5,.suretyRight,7,.excluded⟩],
      0,[.error (.unreadable 25 .notRepeat)]) ∧
    (run badPlan).assess [toD] = none := by
  repeat' first | apply And.intro | rfl

theorem diagnosis :
    (run extra).probe 99 = some (.missing,.unlisted) ∧
    (run extra askQ).probe 25 =
      some (.ineligible (pay 25 4 1 1) .outsideScope,.blocked (.need [20,25])) ∧
    (run extra).probe 25 = some (.ineligible (pay 25 4 1 1) .outsideScope,.outside) ∧
    (run extra).probe 20 = some (.eligible (pay 20 4 1 100) toD,.core) ∧
    (run halfOpen).probe 25 =
      some (.ineligible (pay 25 4 1 2) .outsideScope,.blocked (.boundary 99 100)) ∧
    (run tied).probe 25 =
      some (.ineligible (pay 25 4 1 1) .outsideScope,.blocked (.linked 25)) ∧
    (run conflict).probe 25 = some (.ineligible (pay 25 4 1 1) .outsideScope,.noVersion) := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.AncillaryExpense
