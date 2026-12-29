import Dogma.CessionHeirs
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 16000
namespace Dogma.Cession.Heirs.Tests
open Obligations.ClaimTransfer.Statutory (UniversalEvent)
open Mail.Archive (ledger toRow)
open Cession.Trials (claim)
def input (v : UniversalEvent) (n : Nat) (who : Person) (ok : Bool) (paid : Nat) (r : Right) : Case :=
  let f := ledger 100 [] [toRow 1 3 paid 4 1]
  ⟨{f with claim:=Archive.claim r},v,.decided true ⟨5,2⟩,ok,
    [⟨11,6,.amount 50,.decided true ⟨5,2⟩⟩,⟨12,who,.amount n,.decided true ⟨5,3⟩⟩]⟩

def answer (v : UniversalEvent) (n := 30) (who := 7) (ok := true) (paid := 20)
    (r := claim 100) (t := Moment.mk 5 3) :=
  (divide (input v n who ok paid r) r t).map fun z =>
    (z.1.b.creditor,z.1.b.units,z.2.b.creditor,z.2.b.units)

theorem two :
    answer .inheritance=some (6,50,7,30) ∧ answer .division=some (6,50,7,30) ∧
    answer .division 29=none ∧ answer .division 31=none ∧
    answer .inheritance 30 6=none ∧ answer .inheritance 30 2=none ∧
    answer .division 30 7 false=none ∧
    answer .division 30 7 true 21=none ∧ answer .division 29 7 true 21=some (6,50,7,29) ∧
    answer .inheritance 30 7 true 20 (claim 100 .maintenance)=none ∧
    answer .inheritance 30 7 true 20 (claim 100) ⟨5,2⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Heirs.Tests
