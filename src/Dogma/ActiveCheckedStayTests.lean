import Dogma.ActiveCheckedStay
import Dogma.ActiveRelationTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Plural.Active.Relation.Checked.Tests
open Trials
open Dogma.Plural.Active.Relation.Tests (postponement)

def book (n := 120) (d : Option Moment := some ⟨6,1⟩) : FileAt :=
  {base with debt:={base.debt with file:={base.debt.file with face:=n}},accelerated:=d}
def answer (xs : List Nat) (n := 120) (ev := Evidence.yes) (dayAt := 7) :=
  let r := postponement xs
  let g := r.what.relation
  {r with what:={r.what with relation:={g with duty:=(book n).debt.file,complete:=ev,content:={g.content with given:=⟨dayAt,1⟩}}}}
def shared := answer [20,21]
def left := answer [20]
def dueAt (v : PriorityOf) (r : Objection Promise) (xs : List Wire := [])
    (ls : List Letter := [ask21 4]) (a := book) :=
  reconsider v .fixed .first a (ask21 4) r ⟨ls,xs⟩ (day 10)

theorem sequence :
    dueAt .lasting shared=some (.assess .no,.ready 120 true (.only 21)) ∧
    dueAt .replaced shared=some (.assess .yes,.deferred 120) ∧
    dueAt .unknown shared=none ∧
    dueAt .unknown shared [] [ask21 4] (book 120 none)=some (.assess .yes,.deferred 120) ∧
    dueAt .replaced shared [] [ask21 4] (book 120 (some ⟨7,1⟩))=none ∧
    dueAt .replaced shared [] [ask21 4] (book 120 (some ⟨7,2⟩))=
      some (.assess .no,.ready 120 true (.only 21)) ∧
    dueAt .unknown (answer [20,21] 120 .yes 5)=some (.assess .no,.ready 120 true (.only 21)) := by
  repeat' first | apply And.intro | rfl

def give (i k : Nat) := wire i 21 47 10 k
def letters := [ask20 3,ask21 4]
theorem money :
    dueAt .lasting left [give 3 5] letters=some (.excluded,.ready 120 true (.only 20)) ∧
    dueAt .replaced left [give 3 5] letters=some (.excluded,.ready 73 true (.only 21)) ∧
    dueAt .replaced left [give 19 5] letters=none ∧
    dueAt .replaced left [give 3 6] letters=none ∧
    dueAt .replaced left [give 2 5] letters=none ∧
    dueAt .replaced left [] [ask20 3]=none ∧
    dueAt .replaced (answer [20,21] 120 .unknown)=none ∧
    dueAt .replaced (answer [20,21] 130)=none ∧
    addStay (book 120 none) (answer [20,21] 130).what.relation=book 120 none ∧
    late (addStay (book 120 none) shared.what.relation) 10 21 (day 10)=true ∧
    late (addStay (book 120 none) (answer [20,21] 130).what.relation) 10 21 (day 10)=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Active.Relation.Checked.Tests
