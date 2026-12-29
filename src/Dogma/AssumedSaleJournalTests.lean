import Dogma.AssumedSaleJournal
import Dogma.AssumedAgedTests
set_option autoImplicit false
set_option maxHeartbeats 8700000
set_option maxRecDepth 29000
namespace Dogma.Assumption.Defence.Price.Net.Tests
open Assumption.Defence.Tests (invoice)
open Aged.Tests (transferred last ask old)
def r : Paid := ⟨21,22,⟨4,3⟩,.external ⟨6,1,8,13,.principal⟩⟩
def s : Paid := ⟨21,23,⟨5,4⟩,.external ⟨7,1,8,27,.principal⟩⟩
def former := {old with raised:=⟨4,9⟩}
def latter := {ask with raised:=⟨5,5⟩}
def check (ps : List Aged.Plea) (c:=5) (qty:=45) (twice:=false) (plead:=true)
    (payments:=[s,r]) :=
  let f := {transferred ps 3 4 5 with journal:=payments}
  let b := invoice 1
  let e : Obligations.ReciprocalPerformance.Exchange Person Nat :=
    if twice then ⟨1,6,50,2,by decide,by decide,id,id⟩ else b.exchange
  let p := {b with exchange:=e, delivered:=[⟨21,12,⟨2,1⟩,qty⟩,⟨21,13,⟨1,1⟩,25⟩]}
  (inspect f ⟨f.agreement.ref,[]⟩ (some p) ⟨5,c⟩ last .same plead).toOption.bind fun z =>
    z.hearing.map fun a => (a.remaining,a.againstIncoming)

theorem turns :
    check []=some (60,invoiceFor 30) ∧
    check [] 5 45 false false=some (60,invoiceFor 30) ∧
    check [former]=some (60,invoiceFor 30) ∧
    check [former,latter] 4=some (60,invoiceFor 30) ∧
    check [former,latter] 5=some (60,none) ∧
    check [] 5 45 false true [r,s,r]=some (60,invoiceFor 30) ∧
    check [] 5 45 false true [r,r]=some (87,invoiceFor 57) ∧
    check [] 5 15=some (60,none) ∧ check [] 5 14=some (60,none) ∧
    check [] 5 16=some (60,invoiceFor 1) ∧
    check [] 5 10 true=some (60,invoiceFor 30) ∧
    check [] 5 15 true=some (60,invoiceFor 40) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Defence.Price.Net.Tests
