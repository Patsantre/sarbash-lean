import Dogma.FaultChance
import Dogma.FaultTrials
set_option autoImplicit false
namespace Dogma.Redress.Fault.Chance.Tests
open Trials (file yes no missing harm day breach fire)

def debt := {Cases.part with object:=.money 1,units:=100}
def transfer (d k n : Nat) : Item Delivery := ⟨d,4,day d,⟨k,2,3,.money 1,n⟩⟩
def a := transfer 5 7 60
def b := transfer 7 7 40
def c := transfer 8 8 5

def exampleOf (biz : Bool) : Case :=
  ⟨{file biz yes yes 6 with
    facts:={Trials.info biz with businessPerson:=biz}
    breach:={breach with debt:=debt}},day 3,{harm with units:=9},[a,b,c]⟩
def personalCase := exampleOf false
def trade := exampleOf true
def specially (why : Basis) :=
  {personalCase with facts:={personalCase.facts with
    facts:={personalCase.facts.facts with basis:=why}}}
def run (x : Case) (d : Nat) (v:=View.business) :=
  (review v .text x (day d)).map fun z =>
    (z.decision,z.loan.openAmount,z.harm.openAmount,z.claim)
def own := {personalCase with facts:={personalCase.facts with
  facts:={personalCase.facts.facts with businessPerson:=true}}}
def obstacle := {trade with facts:={trade.facts with events:=[fire 5]}}
def unanswered := {personalCase with facts:={personalCase.facts with review:=⟨missing,missing⟩}}

theorem riskAndLoan :
    run personalCase 5=some (.diligent,40,9,none) ∧
    run personalCase 6=some (.diligent,40,9,none) ∧
    run personalCase 7=some (.diligent,0,9,none) ∧
    run personalCase 8=some (.diligent,0,4,none) ∧
    run unanswered 5=some (.pending,40,9,none) ∧
    run unanswered 6=some (.burden,40,9,some 9) ∧
    run trade 5=some (.pending,40,9,none) ∧
    run trade 6=some (.risk,40,9,some 9) ∧
    run trade 7=some (.risk,0,9,some 9) ∧
    run trade 8=some (.risk,0,4,some 4) ∧
    run own 6 .status=some (.risk,40,9,some 9) ∧
    run own 6 .business=some (.diligent,40,9,none) ∧
    run (specially (.pact 10 .risk)) 6=some (.risk,40,9,some 9) ∧
    run (specially (.statute 16 .risk)) 6=some (.risk,40,9,some 9) ∧
    run obstacle 6=some (.force,40,9,none) := by
  repeat' first | apply And.intro | rfl

theorem separateDebts :
    run {trade with journal:=[a,b,transfer 8 7 5]} 8=some (.risk,0,9,some 9) ∧
    run {trade with journal:=[a,b,c,transfer 9 8 4]} 9=some (.risk,0,0,some 0) ∧
    run {trade with journal:=[a,b,c,transfer 9 8 5]} 9=some (.risk,0,0,some 0) ∧
    (review .business .text {trade with journal:=[a,b,c,transfer 9 8 5]} (day 9)).map
      (fun z => (z.loan.extra,z.harm.extra))=some (0,1) ∧
    run {trade with journal:=[a,a]} 6=none ∧
    run {trade with journal:=[b,a]} 7=none ∧
    run {trade with journal:=[a,{c with what:={c.what with giver:=4}}]} 8=none ∧
    run {trade with journal:=[a,{c with what:={c.what with recipient:=4}}]} 8=none ∧
    run {trade with journal:=[a,transfer 8 9 5]} 8=none ∧
    run {trade with journal:=[transfer 4 8 3]} 6=none ∧
    run {trade with journal:=[transfer 4 7 60]} 6=none ∧
    run {trade with loss:={trade.loss with id:=7}} 6=none ∧
    run {trade with due:=day 4} 6=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Fault.Chance.Tests
