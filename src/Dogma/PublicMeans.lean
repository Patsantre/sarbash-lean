import Dogma.PublicReply
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace Dogma.Secondary.Public
open Life Life.Ledger Revision Integrated Mixed
open PlanCheck.Tests

def frame (o d : Nat) (alone := false) (others : List Event := []) :=
  entry 4 ([security 4,act 4,delivered,send true 1,got 1,ev 7 (.remedies 3 o d false),
    ev 8 (.demand 4 3)] ++ others) {rules with link:=some ⟨8,2,2,some 3⟩,breachD:=some 1,reading:={Surety.contextual with filters:=if alone then .isolated else .together}}

def hearing (s : Integrated.Request) :=
  (Integrated.evaluate s).map fun z =>
    let a := z.answer.principal
    (a.call.bind (fun c => c.within),a.book.remaining,a.oldEstimate.selected,
      a.security.original.remedies.stale,a.oldEstimate.high)

theorem barrier :
    hearing (frame 4 0) = .ok (some false,4,.prohibited,false,some 0) ∧
    hearing (frame 0 4) = .ok (some false,4,.prohibited,false,some 0) ∧
    hearing (frame 4 0 true) = .ok (some true,4,.pass,false,some 4) ∧
    hearing (frame 0 4 true) = .ok (some true,4,.pass,false,some 4) ∧
    hearing (frame 0 0) = .ok (some true,4,.pass,false,some 4) ∧
    hearing (frame 1 0) = .ok (none,4,.partialMeans,false,none) ∧
    hearing (frame 0 1) = .ok (none,4,.partialMeans,false,none) := by
  repeat' first | apply And.intro | rfl

theorem dated :
    hearing (frame 0 0 false [pay 9 2 1]) = .ok (some true,3,.insufficient,true,none) ∧
    hearing (frame 0 0 false [pay 9 2 4]) = .ok (some true,0,.insufficient,true,some 0) ∧
    hearing (frame 0 0 false [ev 9 (.remedies 3 0 0 false)]) =
      .error (.history (.primary (.original (.chronology
        (.atEvent 8 (ev 9 (.remedies 3 0 0 false)) (.repeated (.remedies 3) 7)))))) := by
  repeat' first | apply And.intro | rfl

def balance (day : Nat) (short : Bool) :=
  test (entry 10 ([security 10,act 6,delivered,send true 1,got 1,
      ev 7 (.paid 2 1 2 2) 2] ++ if day = 3 then
        [ev 8 (.paid 2 1 2 1) 3,ev 9 (.remedies 3 0 0 false) 3] else [])
      {rules with breachD:=some 1,contractualConsent:=false,offsetBy:=.unverified,reading:={Surety.contextual with filters:=if short then .isolated else .together}} day)
theorem cohort :
    balance 2 true = some (8,some 4,some 6,none) ∧
    balance 3 true = some (7,some 3,some 6,none) ∧
    balance 2 false = some (8,none,none,none) ∧
    balance 3 false = some (7,some 3,some 6,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Public
