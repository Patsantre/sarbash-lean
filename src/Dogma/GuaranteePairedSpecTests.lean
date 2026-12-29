import Dogma.GuaranteePairedSpec
import Dogma.GuaranteePairedTests
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
namespace Dogma.Guarantee.Match.Title.Spec.Trial
open Assignee.Tests (pack control posted cut)
def x := Title.Tests.original
def q : Record := ⟨x.primary,[],.yes⟩
def probe (r : Record) (m := x) :=
  (verified r m control (pack 4) {posted 4 40 with uid:=6} cut).map
    (fun z => (z.1.acquired.b.units,z.1.acquired.b.creditor,z.2))
def alt (o : Object) := {x with primary:={x.primary with b:={x.primary.b with object:=o}}}
def more := {x with pact:={x.pact with quantity:=101}}
def receipt : Item Dogma.Delivery := ⟨12,7,⟨13,1⟩,⟨11,2,1,.money 1,25⟩⟩
def paid := {q with prior:=[receipt]}
def smaller := {x with primary:={x.primary with b:={x.primary.b with units:=75}},pact:={x.pact with quantity:=75}}
def ok := some (100,4,4,60,60,40)

theorem object :
    probe q=ok ∧ Title.Tests.propose (alt (.money 2))=Title.Tests.accepted ∧
    probe q (alt (.money 2))=none ∧ probe q (alt (.thing 2))=none ∧
    probe {q with secured:=(alt (.thing 2)).primary} (alt (.thing 2))=ok ∧
    Title.Tests.propose more=Title.Tests.accepted ∧ probe q more=none ∧
    probe {q with known:=.unknown}=none := by
  repeat' first | apply And.intro | rfl
theorem before :
    probe paid=none ∧ probe paid smaller=some (75,4,4,60,60,40) ∧
    probe {q with prior:=[receipt,receipt]} smaller=none ∧
    probe {q with prior:=[{receipt with time:=x.source.date}]} smaller=none ∧
    probe {q with prior:=[{receipt with uid:=6}]} smaller=none ∧
    probe {q with prior:=[{receipt with what:={receipt.what with recipient:=3}}]}=ok := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Match.Title.Spec.Trial
