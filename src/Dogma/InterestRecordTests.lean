import Dogma.InterestRecord
import Dogma.InterestEntitlementTests
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
namespace Dogma.Overdue.Period.Damage.Entitlement.Record.Tests
open Entitlement.Tests (day proof document)
open Period.Tests (yearly)
def paper : Document := ⟨document 55 .sameDay,day.fact,.retention,day.start⟩
def look (c : Case) (d := paper) := check c Trials.responsible yearly 365 (fun _ => 365) (proof 55) d
def changed := {day with
  book:={day.book with reason:={day.book.reason with cause:=.evasion}},
  fact:=GroundProof.Trial.record .evasion (.returnDue 10000 .yes)}
def held := {day with
  fact:={day.fact with evidence:={day.fact.evidence with what:=.held 10001 .no}}}
def later := {changed with fact:={changed.fact with dated:=⟨5,9⟩}}
def revised := {paper with original:=later.fact,cause:=.evasion}
def success := some (50,Verdict.allowed 5 0 5)
theorem address :
    look day=success ∧ ready changed=true ∧ ready held=true ∧ ready later=true ∧
    changed.fact.decision=day.fact.decision ∧ look changed=none ∧ look held=none ∧
    look changed {paper with original:=changed.fact}=none ∧
    look changed {paper with original:=changed.fact,cause:=.evasion}=success ∧
    look later revised=none ∧
    look later {revised with finding:={paper.finding with date:=⟨5,9⟩}}=success ∧
    look {day with book:={day.book with complete:=4}}=none ∧
    look {day with book:={day.book with complete:=5}}=success := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Damage.Entitlement.Record.Tests
