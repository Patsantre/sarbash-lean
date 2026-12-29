import Dogma.RiskTaxLink
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000
namespace Dogma.Indemnify.Increase.Tax.Ledger.Tests
open Indemnify.Trials (window day loss)
def bill := loss Tax.personal 32 60
def report (x : Refusal) (l := bill) : Submission := ⟨link Tax.personal,l,x⟩
def file (x : Refusal) (j : Option Decision) : File :=
  ⟨Tax.personal,Indemnify.Trials.event Tax.personal,true,some (day 19),contribution x,j⟩
def examine (x : Refusal) (j := some judgment) (l := bill) (w := window) :=
  consider (file x j) {w with attribution:=.direct} l (report x)
def award (n : Nat) := examine refusal (some {judgment with award:=n})
theorem size :
    award 45=some (.adjudicated 60 45) ∧ award 44=none ∧
    award 46=some (.adjudicated 60 46) ∧ award 60=some (.adjudicated 60 60) ∧
    award 61=none ∧ examine refusal none=some (.awaitingAct 60 .waiting) ∧
    examine {refusal with degree:=some .gross}=none ∧
    examine {refusal with amount:=14}=none ∧
    examine {refusal with submitted:=some (day 4)}=none ∧
    examine {refusal with submitted:=some (day 4)} none=some (.awaitingAct 60 (.confirmed 60)) ∧
    examine {refusal with finding:=⟨day 21,.yes⟩}=none ∧
    examine {refusal with finding:=⟨day 21,.yes⟩} none=some (.awaitingAct 60 (.confirmed 60)) := by
  repeat' first | apply And.intro | rfl

theorem origin :
    examine refusal (some judgment) {bill with unit:=33}=none ∧
    examine refusal (some judgment) {bill with id:=33}=none ∧
    examine refusal (some judgment) {bill with bearer:=3}=none ∧
    examine refusal (some {judgment with duty:=6})=none ∧
    examine refusal (some {judgment with known:=day 15})=none ∧
    examine refusal (some judgment) bill {window with seen:=day 19}=
      some (.awaitingAct 60 .waiting) ∧
    examine {refusal with finding:=⟨day 8,.yes⟩}=none ∧
    consider (file refusal (some judgment)) {window with attribution:=.direct}
      bill {report refusal with link:={link Tax.personal with recipient:=9}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Increase.Tax.Ledger.Tests
