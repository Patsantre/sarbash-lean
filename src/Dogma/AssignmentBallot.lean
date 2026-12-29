import Dogma.AssignmentPostingTests

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Verified.Trial
open Forms Trials Sample

def approvalAt (waive : Bool) (t : Moment) : Cession.Approval :=
  ⟨prepay.price.event.move,10,t,waive⟩

def changed (r : Controls) :=
  {r with checks:={r.checks with votes:={r.checks.votes with
      approvals:=[approvalAt true (day 6)]}}}

theorem oneConsent :
    net prepay (statement 40) (changed (limited 59)) = .error .requiresDecision ∧
    net prepay (statement 40) (changed (limited 60)) = .ok 40 ∧
    net prepay (statement 40) (changed (limited 59 11)) = .ok 40 ∧
    net prepay (statement 40) (changed two) = .error .requiresDecision ∧
    atRisk prepay (changed (limited 59)) = .error .requiresDecision ∧
    covered (limited 59) 60 (approvalAt true (day 6)) = false ∧
    covered (limited 59) 60 (approvalAt true (day 5)) = true ∧
    covered (limited 59) 60 {approvalAt true (day 6) with
      transfer := {prepay.price.event.move with id := 32}} = true := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Triangle.ByAssignment.Current.Verified.Trial
