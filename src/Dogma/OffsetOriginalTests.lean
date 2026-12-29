import Dogma.OffsetOriginalRight
import Dogma.OffsetDatesCases
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 31000
namespace Dogma.Offset.Register.Audit.Dates.Roles.Trials
open Dates.Examples Register.Tests
def prior (deal : Nat) (due := 4) (law:=true) :=
  let f := terms due law true true
  {f with d:={f.d with active:={f.d.active with b:={f.d.active.b with deal:=deal}}}}
def claim17 := prior 17
def arrival := receipt 42 132 3 1
def nextCopy := receipt 43 132 3 2
def ask (f paper legal : Hearing.File) (es := [arrival]) :=
  let r := index (folders f)
  let m := Copies.grounded (fun k => if k=132 then some (Mandate.expected paper) else none)
  let g := evidence legal legal.d.active.permittedEarly
  (review g m r {} .either (kind .other) es ⟨5,1⟩).map fun results =>
    results.map fun y => y.2.map fun z =>
      (z.1.ledger.offset 10,z.1.ledger.offset 20,z.1.lines.map Line.action,z.1.failure)
abbrev Outcome := Except Fault (List (Option (Nat × Nat × List Change × Option (Key × Issue))))
def granted (more : List Change:=[]) : Outcome := .ok [some (1,1,(.net 32 10 20 1)::more,none)]
def unmatched : Outcome := .ok [some (0,0,[],some (42,.wrongText 132))]
def absent : Outcome := .error (.statements [(42,.active)])
def passive := prior 17 4 false
theorem paperAndLaw :
    ask claim17 claim17 claim17=granted ∧
    ask claim17 claim17 claim17 [arrival,nextCopy]=granted [.duplicate] ∧
    ask (prior 93) claim17 claim17=absent ∧
    ask (prior 94) (prior 94) claim17=absent ∧
    ask (prior 17 5) (prior 17 5) claim17=absent ∧
    ask (prior 93) claim17 (prior 93)=unmatched ∧
    ask (prior 17 5) claim17 (prior 17 5)=unmatched ∧
    ask (prior 93) (prior 93) (prior 93)=granted ∧
    ask passive passive passive=.ok [some (0,0,[.stop 32],none)] ∧
    ask passive passive passive [receipt 42 132 4 0]=granted ∧
    ask claim17 claim17 claim17 [receipt 42 132 3 1 5]=.ok [some (0,0,[.ignored],none)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Register.Audit.Dates.Roles.Trials
