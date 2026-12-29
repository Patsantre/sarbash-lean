import Dogma.RiskJoinedBalance
import Dogma.RiskAfterTests


set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 32000
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Suits.Trials
open Indemnify.Trials (day remit)
open Litigation.Tests (make)

def first := make .creditor (day 4)

def second : File :=
  let g := make .creditor (day 4) (day 3) 8
  let report := {g.facts.report with caseId:=13}
  let sale := {g.facts.sale with cause:=13}
  let doc := {g.agreement.original with deed:=sale}
  let loss := {g.facts.loss with event:=13,id:=65,unit:=65,gross:=7,since:=day 9,due:=day 9}
  let c := {g.facts with report,sale,incident:={g.facts.incident with key:=13},loss}
  {g with
    facts:=c, agreement:={g.agreement with original:=doc},
    evidence:=g.evidence.map fun w => {w with filing:=report}}

def pay := remit 2 3
def later := {pay with uid:=16,time:=day 12}
def row (f : File) (xs : List Wire) : Row := ⟨{f with payments:=xs},[]⟩
def book (a c : List Wire) (m : List Mark) : Book :=
  ⟨first.agreement,first.facts.base,first.date,Survival.judgment .valid,
   m,.yes,[row first a,row second c]⟩
def on12 := book [pay] [] [(12,pay)]
def on13 := book [] [pay] [(13,pay)]
def twice := book [pay] [pay] [(12,pay),(13,pay)]
def two := book [pay] [later] [(12,pay),(13,later)]
def both (b : Book) := (answer b).map Prod.snd

theorem twoSuits :
    answer (book [] [] []) =
      some ([(12,⟨5,0,5,0⟩),(13,⟨7,0,7,0⟩)],⟨12,0,12,0⟩) ∧
    answer on12 = some ([(12,⟨5,3,2,0⟩),(13,⟨7,0,7,0⟩)],⟨12,3,9,0⟩) ∧
    answer on13 = some ([(12,⟨5,0,5,0⟩),(13,⟨7,3,4,0⟩)],⟨12,3,9,0⟩) ∧
    answer two = some ([(12,⟨5,3,2,0⟩),(13,⟨7,3,4,0⟩)],⟨12,6,6,0⟩) := by
  repeat' first | apply And.intro | rfl

theorem identity :
    answer twice = none ∧ answer {twice with marks:=on12.marks} = none ∧
    answer {on12 with marks:=on13.marks} = none ∧
    answer {on12 with marks:=[]} = none ∧
    answer {on12 with marks:=[(12,pay),(13,later)]} = none ∧
    answer {on12 with full:=.unknown} = none ∧
    answer {two with marks:=[(13,later),(12,pay)]} = none ∧
    answer {two with rows:=[row first [pay], row first [later]]} = none := by
  repeat' first | apply And.intro | rfl

def nextOnly (x : Wire) := book [pay] [x] [(12,pay),(13,x)]
def firstOnly (x : Wire) := book [x] [] [(12,x)]
def for13 (w : File) : Book := {on12 with rows:=[row first [pay],row w []]}

theorem variation :
    answer (nextOnly {later with uid:=15}) = none ∧
    answer (nextOnly {later with time:=day 11}) = none ∧
    answer (nextOnly {later with what:={later.what with recipient:=3}}) = none ∧
    answer (nextOnly {later with time:=day 8}) = none ∧
    answer (firstOnly {pay with what:={pay.what with giver:=9}}) = none ∧
    answer (for13 {second with facts:={second.facts with
      loss:={second.facts.loss with unit:=64}}}) = none ∧
    answer (for13 {second with date:={second.date with cut:=day 15}}) = none ∧
    answer (for13 {second with agreement:=first.agreement}) = none ∧
    both (firstOnly (remit 2 6)) = some ⟨12,5,7,1⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Suits.Trials
