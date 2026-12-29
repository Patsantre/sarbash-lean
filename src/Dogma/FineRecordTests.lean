import Dogma.FineRecord
import Dogma.FineLossTests
set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Dogma.Forfeit.Court.Bench.Record.Tests
open Redress.Fault.Trials (day)
open Bench.Tests (suit proof noneFiled)
open Writing.Trials (office)
open Law.File.Fine.Tests (x sheet unknown)
open Compensate.Tests (damage)
def seen : File := ⟨suit,proof⟩
def changed := {suit with page:={x with papers:={x.papers with coin:=42}}}
def larger := {suit with page:=sheet {office with tariff:=⟨50,0,none⟩},original:=50}
def heard (f c) := admissible text .preserve f c 3
def total (f c d) := balance text .preserve f c 3 d (day 6) (day 9) []
theorem transfer :
    common text .preserve changed proof 3=true ∧ common text .preserve larger proof 3=true ∧
    heard seen changed=false ∧ heard seen larger=false ∧ heard seen suit=true ∧
    heard ⟨changed,proof⟩ changed=true ∧ heard ⟨larger,proof⟩ larger=true ∧
    heard ⟨suit,noneFiled⟩ suit=false ∧
    heard ⟨{suit with page:=unknown},proof⟩ {suit with page:=unknown}=false := by
  repeat' first | apply And.intro | rfl

theorem award :
    total seen suit damage=some ⟨3,1,3,1,0⟩ ∧
    total seen larger damage=none ∧ total seen changed {damage with currency:=42}=none ∧
    total ⟨changed,proof⟩ changed damage=none ∧
    total ⟨changed,proof⟩ changed {damage with currency:=42}=some ⟨3,1,3,1,0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Court.Bench.Record.Tests
