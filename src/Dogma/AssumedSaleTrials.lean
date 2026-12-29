import Dogma.AssumedSaleCap
import Dogma.AssumedAgedTests
set_option autoImplicit false
set_option maxHeartbeats 8100000
set_option maxRecDepth 29000
namespace Dogma.Assumption.Defence.Price.Trials
open Defence.Tests (invoice)
open Aged.Tests (t last ask hearing rest)
def run (f : Defence.File) (b:=some (invoice 60)) (k:=Series.same) :=
  (inspect f ⟨f.agreement.ref,[]⟩ b ⟨6,0⟩ last k true).toOption.map fun v =>
    (v.beforeDeliveryReview,v.hearing.map fun a => (a.remaining,a.againstIncoming))
def rows (xs : List Delivered) : Option Bill := some {invoice 60 with delivered:=xs}
def common := Aged.Tests.business [] 7 t 10 12
def omitted := rows [⟨22,12,⟨1,0⟩,60⟩]
def tooSoon : Defence.File :=
  let f := Aged.Tests.business []
  {f with debt:={f.debt with time:=⟨2,0⟩}}
theorem panels :
    run (Aged.Tests.business [])=rest ∧ run (Aged.Tests.business [ask])=some (none,some (90,none)) ∧
    run (Aged.Tests.business []) none=some (invoiceFor 90,none) ∧
    run (Aged.Tests.business []) (rows [])=some (invoiceFor 90,some (90,none)) ∧
    hearing (Aged.Tests.business []) omitted=some (invoiceFor 90,some (90,none)) ∧
    run (Aged.Tests.business []) omitted=none ∧
    hearing common=rest ∧ run common=none ∧
    run common (some (invoice 60)) .independent=rest ∧
    hearing tooSoon=rest ∧ run tooSoon=none ∧
    run (Aged.Tests.business []) (rows [⟨21,12,⟨1,0⟩,60⟩,⟨21,12,⟨1,0⟩,60⟩])=rest ∧
    run (Aged.Tests.business []) (rows [⟨21,12,⟨1,0⟩,60⟩,⟨21,12,⟨1,0⟩,40⟩])=none ∧
    run (Aged.Tests.business []) (rows [⟨21,12,⟨1,0⟩,30⟩,⟨21,13,⟨1,1⟩,30⟩])=rest ∧
    run (Aged.Tests.business []) (rows [⟨21,12,⟨1,0⟩,30⟩,⟨21,13,⟨1,0⟩,30⟩])=none ∧
    run (Aged.Tests.business []) (some {invoice 60 with exchange:={(invoice 60).exchange with customer:=7}})=none ∧
    run (Aged.Tests.business []) (some {invoice 60 with exchange:={(invoice 60).exchange with provider:=2}})=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Defence.Price.Trials
