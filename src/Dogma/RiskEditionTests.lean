import Dogma.RiskEdition
import Dogma.RiskCausesTests
set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 20000000
namespace Dogma.Indemnify.Causes.Edition.Tests
open Causes.Tests (steps chosen file)
def signed : Attachment := ⟨steps.terms,{Measure.Tests.written with steps:=⟨14,3,8⟩},.yes⟩
def next : File := {steps with
  terms:={steps.terms with risk:=.restriction 41},
  event:={steps.event with risk:=.restriction 41},
  report:={steps.report with fact:=.prohibition 41 4 .yes},
  rows:=steps.rows.map fun r => {r with loss:={r.loss with risk:=.restriction 41}}}
def useFile (f : File) (p : Option Attachment := some signed) :=
  (run .requireMethod f p).map (fun rs => rs.map Prod.snd)

theorem stale :
    chosen next=[some 8] ∧ useFile steps=some [some 8] ∧ useFile next=none ∧
    useFile next (some {signed with clause:=next.terms})=some [some 8] ∧
    useFile steps (some {signed with proven:=.unknown})=none ∧
    useFile steps (some {signed with clause:={steps.terms with target:=4}})=none ∧
    useFile steps (some {signed with clause:={steps.terms with subject:=.own 30}})=none ∧
    useFile steps (some {signed with method:={signed.method with steps:=⟨14,2,8⟩}})=none := by
  repeat' first | apply And.intro | rfl

theorem articles :
    useFile steps none=none ∧ useFile {steps with extra:=none}=none ∧
    useFile {steps with extra:=none} none=some [none] ∧
    useFile {steps with rows:=(file .yes).rows}=some [some 3] ∧
    useFile {steps with rows:=(file .conflict).rows}=some [] ∧
    useFile (file .no) none=some [some 15] ∧ useFile (file .yes) none=some [some 10] := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Causes.Edition.Tests
