import Dogma.ReplyExamples
import IntegratedCases
import FixPlanTests
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 16000
namespace Dogma.Secondary.Public
open Life Life.Ledger Revision Integrated Mixed
open PlanCheck.Tests
def security (n : Nat) (sub := true) := ev 2 (.security 2 n sub)
def delivered := ev 4 (.demandReceived 3)
def act (n : Nat) := ev 3 (.demand 2 n)
def send (f : Bool) (d : Nat) := ev 5 (.replySent 3 f) d
def got (d : Nat) := ev 6 (.replyReceived 5) d

def entry (n : Nat) (xs : List Event) (p : Life.Model.Rules) (cut := 1) :=
  Integrated.Tests.recorded {input n xs [] {} cut with
     story:={ (input n xs [] {} cut).story with rules:=p}}

def delay (v : Clock) (day : Nat) (sent := 4) :=
  entry 100 [security 100,act 100,delivered,ev 5 (.replyDeadline 3 5),
     ev 6 (.replySent 3 false) sent,ev 7 (.replyReceived 6) day,ev 8 (.remedies 3 0 0 false) 6]
    {rules with breachD:=some 1,reading:={Surety.contextual with
      reply:=if v == Clock.dispatch then .dispatch else .receipt}} 6

def test (s : Integrated.Request) :=
  (Integrated.evaluate s).toOption.map fun z =>
    let a := z.answer.principal
    (a.book.remaining,a.oldEstimate.low,a.oldEstimate.high,a.oldEstimate.certain)

def transfer (x : Nat) :=
  entry 100 [ev 2 (.agreed .creditorAndIncoming true false),ev 3 (.demand 3 100),delivered,
    send true 1,got 1,ev 7 (.remedies 3 x 0 false)] {rules with breachN:=some 1}
def review (s : Integrated.Request) :=
  (Integrated.evaluate s).toOption.map fun z =>
    let a := z.answer.principal
    (a.transfer.mode?,a.original.ceiling,a.original.asPrimary,a.incoming.asPrimary,a.secondaryD)

theorem observed :
    test (delay .dispatch 6) = some (100,some 0,some 0,some 0) ∧
    test (delay .receipt 6) = some (100,some 100,some 100,some 100) ∧
    test (delay .receipt 5) = some (100,some 0,some 0,some 0) ∧
    test (delay .receipt 6 5) = test (delay .receipt 6) ∧
    test (delay .dispatch 6 5) = test (delay .dispatch 6) := by
  repeat' first | apply And.intro | rfl

theorem exposure :
    review (transfer 0) = some (some Life.Transfer.Mode.subsidiary,some 100,none,some 100,some 100) ∧
    review (transfer 40) = some (some Life.Transfer.Mode.subsidiary,some 100,none,some 100,none) ∧
    review (transfer 100) = some (some Life.Transfer.Mode.subsidiary,some 100,none,some 100,some 0) := by
  repeat' first | apply And.intro | rfl

theorem original {s : Integrated.Request} {p : Integrated.Policy} {z : Integrated.Report}
    (run : Integrated.evaluate s p = .ok z)
    (v : z.answer.principal.transfer.mode? = some Life.Transfer.Mode.subsidiary)
    (h : z.answer.principal.transfer.original = some true)
    (n : z.answer.principal.book.remaining ≠ 0) :
    Revision.evaluate s.input = .ok z.answer ∧
    z.answer.principal.original.ceiling = some z.answer.principal.book.remaining ∧
    z.answer.principal.original.asPrimary = none := by
  refine ⟨(Integrated.graph.mp run).1.primary,?_⟩
  simp [Life.Model.Answer.original,Life.Model.liability,Life.Model.ordinaryD,v,h,n]

end Dogma.Secondary.Public
