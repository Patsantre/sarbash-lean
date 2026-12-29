import Dogma.DischargeMoment
set_option autoImplicit false
set_option maxHeartbeats 9800000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.Termination.Tests
open Life Life.Ledger Revision Integrated Comparison
open Repeat.Tests.Live
def split := form 2 [contract 1,tick 3 (.paid 2 1 2 1),tick 4 (.paid 2 1 2 1)]
def noMail (i : Integrated.Request) (n : Nat) (s : Packet) :=
  (docket i n {s with asOf:=⟨1,4⟩}).toOption.map fun a => (a.duty.paid.order,a.sent,a.received)

def closed (i : Integrated.Request) (n : Nat) := do
  let z ← (Integrated.evaluate i strict).toOption
  let l ← z.answer.principal.book.lookup n
  let a := z.answer.principal
  let x := here l a.h (Life.Model.facts a.h a.rules a.book true)
    a.security.facts 2 a.security.original.cover a.security.original.breach
  return (l.prior,l.credited,l.remaining,x.covered,x.maximum)
def other := form 2 [contract 1,tick 3 (.paid 4 1 2 1),tick 4 (.paid 2 1 2 1)]
theorem inDay :
    summary split 3=some (false,false,.noDischarge) ∧
    summary split 4=some (true,true,.live 1) ∧
    noMail split 3 Check.early=none ∧
    noMail split 4 Check.early=some (4,.pending,.pending) ∧
    noMail split 4 (Check.given [])=some (4,.missed,.missed) ∧
    closed split 4=some (1,1,0,some 0,some 0) ∧
    summary other 4=some (true,false,.exhausted) ∧
    closed other 4=some (1,1,0,some 0,some 0) ∧
    noMail other 4 (Check.given [])=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Immediate.Termination.Tests
