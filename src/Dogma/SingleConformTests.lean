import Dogma.SingleConformInput
import Dogma.ConformJointTests

set_option autoImplicit false
namespace Dogma.SingleConform.Trials
open Standard Standard.Conform Standard.Conform.Tests Quality
open Standard.Conform.Joint (strong)
open Standard.Conform.Joint.Tests (start both)

def late := truck 5 true
def onTime := truck 2 true
def first : Moment := ⟨5,1⟩


theorem one :
    Trace.Admissible [late.act] ∧
    judge .jointly [whenDue] late = .no ∧
    search .jointly [whenDue] [late] = .unknown ∧
    search .jointly [whenDue] [] = .unknown ∧
    search .jointly [whenDue] [onTime] = .yes ∧
    strong .jointly [whenDue] [onTime] late = .no ∧
    (∃ b, Meets .jointly [whenDue] b) ∧
    judge .jointly [whenDue] onTime = .yes ∧
    assess .jointly [whenDue] [onTime] onTime = .yes ∧
    strong .jointly [whenDue] [onTime] onTime = .yes := by
  refine ⟨(Trace.ordered_iff _).mp rfl,?_,?_,?_,?_,?_,⟨onTime,(yes_iff ..).mp rfl⟩,?_,?_,?_⟩ <;> rfl

theorem gaps :
    judge .jointly [] late = .unknown ∧
    judge .jointly [fixed []] late = .unknown ∧
    judge .bySource [fixed []] late = .unknown ∧
    judge .anyRule [fixed []] late = .unknown ∧
    judge .jointly [ambiguous] late = .unknown ∧
    judge .jointly [clash] late = .conflict ∧
    judge .jointly [ambiguous,whenDue] late = .no ∧
    judge .jointly [clash,whenDue] late = .no ∧
    judge .jointly [ambiguous,whenDue] onTime = .unknown ∧
    judge .jointly [question (.resolved ⟨9,5⟩) instant] late = .yes := by
  repeat' first | apply And.intro | rfl



theorem noCommon :
    (¬ ∃ e, Meets .jointly [whenDue,start 3] e) ∧
    (¬ ∃ e, Meets .jointly [both 3] e) := by
  constructor
  · intro h
    obtain ⟨xs,p⟩ := (obtainable .jointly [whenDue,start 3] late).mpr ⟨rfl,h⟩
    exact Conform.Joint.Tests.separate xs late p
  · intro h
    obtain ⟨xs,p⟩ := (obtainable .jointly [both 3] late).mpr ⟨rfl,h⟩
    exact Conform.Joint.Tests.joined xs late p

theorem constraints :
    assess .jointly [whenDue,start 3] shown late = .no ∧
    assess .jointly [both 3] shown late = .unknown ∧
    judge .jointly [whenDue,start 3] late = .no ∧
    judge .jointly [both 3] late = .no ∧
    strong .jointly [whenDue,start 3] shown late = .unknown ∧
    strong .jointly [both 3] shown late = .unknown ∧
    report .jointly goods ⟨5,3⟩ late = ⟨.no,.no⟩ ∧
    qualified .jointly goods ⟨5,3⟩ late = .conflict ∧
    report .jointly goods ⟨5,2⟩ late = ⟨.no,.yes⟩ ∧
    qualified .jointly goods ⟨5,2⟩ late = .no ∧
    strong .jointly [both 2] [late] late = .unknown ∧
    strong .jointly [both 2] [onTime] late = .no := by
  repeat' first | apply And.intro | rfl

def move (e : Event) (t : Moment) := {e with act := {e.act with time := t}}
def dayTwo := {goods with due := ⟨2,0⟩}
def dayFive := move late ⟨5,0⟩


theorem absolute :
    let qs := questions dayTwo ⟨2,0⟩
    assess .jointly qs [dayFive] dayFive = .unknown ∧
    strong .jointly qs [dayFive] dayFive = .unknown ∧
    observe .jointly dayTwo ⟨2,0⟩ ⟨5,0⟩ (some dayFive) = some ⟨.no,.yes⟩ ∧
    observe .jointly dayTwo ⟨2,0⟩ ⟨4,99⟩ (some dayFive) = none ∧
    observe .jointly dayTwo ⟨2,0⟩ ⟨5,0⟩ none = none ∧
    report .jointly dayTwo ⟨2,0⟩ (move dayFive ⟨2,0⟩) = ⟨.yes,.yes⟩ ∧
    report .jointly dayTwo ⟨2,0⟩ (move dayFive ⟨1,0⟩) = ⟨.no,.yes⟩ := by
  repeat' first | apply And.intro | rfl


theorem wholeDay :
    let e := move onTime ⟨2,99⟩
    let o := Timing.order goods.claim goods.atPlace (Timing.day 2) e
    check .jointly o ⟨2,0⟩ e = .yes ∧
    check .jointly dayTwo ⟨2,0⟩ e = .no ∧
    Timing.timelyTender .together goods.claim goods.atPlace (Timing.day 2) e = true ∧
    Timing.timelyTender .together goods.claim goods.atPlace (Timing.day 2) dayFive = false := by
  repeat' first | apply And.intro | rfl

def revise (f : Delivery → Delivery) : Event :=
  {onTime with act := {onTime.act with what := f onTime.act.what}}

def readOne (e : Event) := observe .jointly goods first ⟨5,5⟩ (some e)

theorem controls :
    readOne late = some ⟨.no,.yes⟩ ∧
    readOne (truck 5 false) = some ⟨.no,.yes⟩ ∧
    readOne (truck 3 true) = some ⟨.no,.yes⟩ ∧
    readOne onTime = some ⟨.yes,.yes⟩ ∧
    readOne (truck 2 false) = some ⟨.yes,.yes⟩ ∧
    readOne (truck 1 true) = some ⟨.yes,.yes⟩ ∧
    readOne (truck 0 true) = some ⟨.no,.yes⟩ ∧
    readOne {onTime with place := 8} = some ⟨.no,.yes⟩ ∧
    readOne (revise fun d => {d with giver := 11}) = some ⟨.no,.yes⟩ ∧
    readOne (revise fun d => {d with recipient := 21}) = some ⟨.no,.yes⟩ ∧
    readOne (revise fun d => {d with units := 49}) = some ⟨.no,.yes⟩ ∧
    readOne (revise fun d => {d with object := .thing 13}) = some ⟨.no,.yes⟩ ∧
    readOne (revise fun d => {d with forKey := 7}) = none ∧
    readOne {onTime with act := {onTime.act with deal := 4}} = none ∧
    observe .jointly {goods with claim := {goods.claim with creditor := 10}}
      first ⟨5,5⟩ (some onTime) = none := by
  repeat' first | apply And.intro | rfl

def sites (xs : List Rule) := {goods with atPlace := xs}
def across := sites [⟨.custom,7⟩,⟨.ordinary,8⟩]
def withinKind := sites [⟨.custom,7⟩,⟨.custom,8⟩]

def spare := sites [⟨.custom,7⟩,⟨.custom,8⟩,⟨.ordinary,7⟩]

theorem readings :
    report .jointly (sites []) first onTime = ⟨.unknown,.unknown⟩ ∧
    report .jointly (sites []) first late = ⟨.no,.unknown⟩ ∧
    qualified .jointly (sites []) first late = .unknown ∧
    report .jointly across first onTime = ⟨.no,.no⟩ ∧
    report .bySource across first onTime = ⟨.yes,.yes⟩ ∧
    report .anyRule across first onTime = ⟨.yes,.yes⟩ ∧
    report .bySource withinKind first onTime = ⟨.no,.no⟩ ∧
    report .anyRule withinKind first onTime = ⟨.yes,.yes⟩ ∧
    report .bySource spare first onTime = ⟨.yes,.yes⟩ ∧
    (inspectKind spare onTime).place = .conflict ∧
    report .anyRule (sites [⟨.law,8⟩,⟨.custom,7⟩]) first onTime = ⟨.no,.yes⟩ ∧
    report .anyRule (sites [⟨.term,7⟩,⟨.law,8⟩]) first onTime = ⟨.no,.no⟩ ∧
    qualified .jointly across first onTime = .conflict ∧
    (inspect .together across onTime).place = .conflict := by
  repeat' first | apply And.intro | rfl



theorem wrongWitness :
    let qs := questions goods first
    let other := revise fun d => {d with recipient := 21}
    let away := {onTime with place := 8}
    assess .jointly qs [other] late = .no ∧
    strong .jointly qs [other,away] late = .unknown ∧
    search .jointly qs [other,away] = .unknown ∧
    strong .jointly qs [onTime] late = .no ∧
    search .jointly qs [onTime] = .yes ∧
    qualified .jointly goods first late = .no := by
  repeat' first | apply And.intro | rfl

open Revision

def request (pos : Nat) : Integrated.Request :=
  let pay := Foundations.toLedger ⟨2,17,⟨5,pos⟩,⟨2,1,2,50⟩⟩
  let input : Revision.Input :=
    ⟨⟨⟨⟨17,1,2,3,4,50,true⟩,5,[⟨1,17,1,1,.opened⟩,pay]⟩,
      some 5,OutsideRole.rules⟩,{},{}⟩
  Integrated.Tests.recorded input

def extra : Cash.Extra := ⟨1,⟨1,1⟩,2,1,first,goods.due,goods.atPlace,7⟩
def cash (pos : Nat) (s := extra) := Cash.run (request pos) Integrated.strict .jointly s

theorem payments :
    cash 5 = .ok (some ⟨.no,.yes⟩) ∧
    cash 2 = .ok (some ⟨.yes,.yes⟩) ∧
    cash 2 {extra with place := 8} = .ok (some ⟨.no,.yes⟩) ∧
    cash 2 {extra with paymentId := 3} = .ok none ∧
    cash 5 {extra with due := ⟨5,5⟩} = .ok (some ⟨.yes,.yes⟩) ∧
    (Integrated.evaluate (request 5) Integrated.strict).map
      (fun z => z.answer.principal.book.remaining) = .ok 0 := by
  repeat' first | apply And.intro | rfl

end Dogma.SingleConform.Trials
