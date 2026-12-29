import Dogma.ReadingTrials
import Dogma.ReadingReceiptTitle
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Dogma.Repeat.Pathway.Cash.Check
open Life Life.Ledger Mixed Revision Integrated Common

set_option maxRecDepth 30000
open Pathway.Tests Pilot
def events (r : Pathway.Step) :=
  let ans := Public.evaluate (.pathway ignorant quiet ⟨4,10⟩ receiptOnly [r])
  (ans.toList.bind fun d : Dossier => d.versions.bind fun v =>
    v.result.toOption.toList.bind fun z => z.h.file.receipts)

def test (r : Pathway.Step) (other := false) : Option (Except Integrated.Error (List Event)) := do
  let [u] := events r | none
  let i := ignorant
  let s := i.base.story
  let e := if other then {u.event with fact:=.paid r.byWhom r.toWhom r.byWhom r.sum} else u.event
  let a := {s.raw with events:=s.raw.events++[e]}
  let b := {s.rules with reimbursements:=s.rules.reimbursements++[u.mark]}
  let j := {i with base:={i.base with story:={s with raw:=a,rules:=b}}}
  some ((Integrated.evaluate j strict).map (·.history))

def directPay : Event := ⟨5,7,4,6,.paid 1 4 2 1⟩
def recourse : Event := ⟨5,7,4,6,.paid 2 4 2 1⟩
theorem throughBoth :
    events receive=[⟨directPay,⟨5,4,.refund⟩,1⟩] ∧
    events one=[⟨recourse,⟨5,4,.repeatRegress⟩,1⟩] ∧
    events choose=[] ∧ events act=[] ∧
    test receive=some (.ok (ignorant.input.story.raw.events++[directPay])) ∧
    test one=some (.ok (ignorant.input.story.raw.events++[recourse])) ∧
    test receive true=some (.error (.history (.primary (.recovery 5 .wrongPersons)))) ∧
    test {receive with byWhom:=2}=none ∧
    test {receive with source:=3}=none ∧
    test {receive with toWhom:=2}=none ∧
    test {receive with id:=4}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Pathway.Cash.Check
