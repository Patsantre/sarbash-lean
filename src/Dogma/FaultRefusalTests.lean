import Dogma.FaultRefusal
import Dogma.LawfulMeasureTests
set_option autoImplicit false
namespace Dogma.Redress.Fault.Refusal.Tests
open Exchange (Remedy)
open ExchangeFile.Recovery.Examples (atPos paid letter against)
def q (k : Remedy) : Objection :=
  ⟨Trials.info true,some .deliberate,⟨Trials.no,Trials.no⟩,
    refusal paid (letter k),against k⟩
def denied := q .abandon
def calculate (r : Objection) (k:=Remedy.abandon) :=
  (examine paid (letter k) (atPos 6) r).map (fun a =>
    (a.breach.kind,resolve .business .text a (atPos 6),award .business .text a (atPos 6) r.reason.loss))

theorem cancellation :
    calculate denied=some (.missing,.lawful,none) ∧
    calculate {denied with ascribed:=some .simple}=some (.missing,.lawful,none) ∧
    calculate {denied with ascribed:=none}=some (.missing,.lawful,none) ∧
    calculate (q .suspend) .suspend=some (.missing,.lawful,none) ∧
    calculate denied .suspend=none ∧
    calculate {denied with omission:={denied.omission with event:=atPos 0}}=none ∧
    calculate {denied with omission:={denied.omission with kind:=.defective}}=none ∧
    calculate {denied with reason:={denied.reason with
      loss:={denied.reason.loss with victim:=2}}}=none ∧
    calculate {denied with omission:={denied.omission with
      debt:={denied.omission.debt with source:=55}}}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Fault.Refusal.Tests
