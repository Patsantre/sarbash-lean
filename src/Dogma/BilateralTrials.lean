import Dogma.BilateralActs
import Dogma.RequiredConductTests
set_option autoImplicit false
namespace Dogma.SingleConform.TwoSides.Trials

open Instruction.Tests (bond first)
def terms5 := Instruction.Tests.terms
def due : Moment := ⟨5,9⟩
def list := delivery terms5 first due
def paper : Item Receipt := ⟨103,31,⟨5,1⟩,⟨102,2,1⟩⟩
def proper : Run := ⟨Instruction.Tests.delivery 5,some paper,true,false,.no⟩
def different := {proper with event := {proper.event with place := 9}}
def late := {paper with time := ⟨5,10⟩}
def question := inspect bond list proper

theorem parties :
    question proper = some ⟨.yes,.yes,.yes,[]⟩ ∧
    question different = some ⟨.no,.yes,.no,[(1,2,.condition)]⟩ ∧
    question {proper with paper := some late} = some ⟨.yes,.no,.no,[(2,3,.condition)]⟩ ∧
    question {different with paper := some late} =
      some ⟨.no,.no,.no,[(1,2,.condition),(2,3,.condition)]⟩ ∧
    question {proper with paper := some {paper with time := due}} = question proper ∧
    question {proper with paper := some {paper with time := ⟨5,0⟩}} =
      some ⟨.yes,.no,.no,[(2,3,.condition)]⟩ := by
  repeat' first | apply And.intro | rfl

theorem negative :
    question {proper with paper := none, complete := false} = some ⟨.yes,.unknown,.unknown,[]⟩ ∧
    question {proper with paper := none} = some ⟨.yes,.no,.no,[(2,3,.condition)]⟩ ∧
    question {proper with paper := some {paper with what := ⟨102,1,2⟩}} =
      some ⟨.yes,.no,.no,[(2,3,.condition)]⟩ ∧
    question {proper with paper := some {paper with what := ⟨202,2,1⟩}, complete := false} =
      some ⟨.yes,.unknown,.unknown,[]⟩ ∧
    question {proper with event := {proper.event with act := {proper.event.act with deal := 41}}} =
      some ⟨.no,.unknown,.no,[(1,1,.performanceRule)]⟩ ∧
    inspect bond list different proper = none ∧
    inspect {bond with creditor := 1} list proper proper = none := by
  repeat' first | apply And.intro | rfl

def attempt (p : Evidence) := {proper with calls := true, purpose := p}

theorem purpose :
    (∀ p, question (attempt p) = question proper ∧ doubleAim (attempt p) = p) ∧
    doubleAim proper = .no ∧
    Faith.assurance ⟨true,proper.event.received,true,true⟩ = some (false,true) ∧
    Faith.assurance ⟨true,proper.event.received,true,false⟩ = some (false,false) := by
  exact ⟨fun _ => ⟨rfl,rfl⟩,rfl,rfl,rfl⟩

theorem notVacuous (v) :
    Instruction.Required v (list.map item) (For list .creditor) ∧
    Instruction.Required v (list.map item) (For list .debtor) ∧
    Instruction.Required v (list.map item) (fun a => a ≠ different) := by
  have m : mandate bond list proper = true := rfl
  exact ⟨(each_party v _ _ _ m _).1,(each_party v _ _ _ m _).1,
    excludes v _ _ _ _ m 1 2 .condition (List.mem_cons_self ..)⟩

open Injury.Restraint
open Injury.Restraint.Trials (t buy offer)
open Redress.Fault.Trials (day)
open Ban

theorem restraint :
    observed .holder t (day 4) (day 8) true [buy] = .yes ∧
    observed .holder t (day 4) (day 8) true [buy,offer] = .no ∧
    observed .holder t (day 4) (day 8) false [offer] = .no ∧
    observed .holder t (day 4) (day 4) true [offer] = .unknown ∧
    observed .holder t (day 4) (day 8) false [buy] = .unknown ∧
    observed .holder t (day 4) (day 8) true [{offer with holder:=4}] = .yes ∧
    observed .maker t (day 4) (day 8) true [{offer with holder:=4}] = .no ∧
    observed .holder {t with compatible:=.unknown} (day 4) (day 8) true [] = .unknown ∧
    observed .holder t (day 4) (day 8) true [{offer with established:=.conflict}] = .conflict := by
  repeat' first | apply And.intro | rfl

end Dogma.SingleConform.TwoSides.Trials
