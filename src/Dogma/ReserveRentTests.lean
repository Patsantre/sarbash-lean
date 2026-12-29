import Dogma.ReserveRent
import Dogma.ForfeitFineTests
import Dogma.ReserveTrials
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 7000000
namespace Dogma.Reserve.Prospect.Trial
open Reserve.Tests (base t pact payment instruction)
open Obligations.SecurityPayment (Basis)
def terms (k : Basis) : Terms := ⟨pact,⟨0,1⟩,1,10,k⟩
def x (k : Basis) := {base with due:={base.due with basis:=k}}
def early : Moment := ⟨1,1⟩
def made (k) := openingEntry (terms k) payment early
def cut (k) (u : Moment := t) := balances (terms k) (x k) .automatic .independent u

theorem scope :
    made .payment=some (3,2,0,false,false) ∧ made .penalty=made .payment ∧
    made .loss=made .payment ∧ made .difference1062=made .payment ∧ made .delivery=none ∧
    openingEntry (terms .loss) {payment with sent:=9} early=none ∧
    openingEntry {(terms .loss) with datedAt:=early} payment early=none ∧
    applyTo (terms .penalty) base .automatic .independent t=none ∧
    applyTo (terms .loss) base .automatic .independent early=some 0 ∧
    cut .loss ⟨2,9⟩=some (0,8,10) ∧ cut .loss ⟨3,0⟩=some (8,0,2) ∧
    cut .penalty=cut .loss ∧ cut .difference1062=cut .loss ∧
    balances (terms .loss) base .exercise .independent t=some (0,8,10) ∧
    balances (terms .loss) {base with instruction:=some instruction} .exercise .independent t=
      some (8,0,2) ∧
    balances (terms .loss) {base with due:={base.due with amount:=18}} .automatic .independent t=
      some (10,8,0) := by
  repeat' first | apply And.intro | rfl

open Forfeit.Law.File.Fine.Tests (story)
open Forfeit.Writing.Trials (office)
def moved (p : Nat) :=
  let a := story p
  let b := {a.calendar.debt with object:=.money 1}
  let f := a.incident.file
  let o := {office with subject:=[(b,.delay)]}
  {a with papers:={a.papers with draft:=some o}, calendar:={a.calendar with debt:=b}, incident:={a.incident with file:={f with breach:={f.breach with debt:=b}}}}

def rent : Terms := ⟨⟨true,4,2,3,.money 1,8,9,⟨8,1⟩⟩,⟨0,1⟩,1,10,.penalty⟩
def s : Rent.Review := ⟨rent,{payment with deal:=4},⟨7,0⟩,7,none,false⟩
def order : Order := ⟨4,8,3,⟨7,1⟩,false⟩
def sent := {s with order:=some order}
def run (a : Rent.Review) (p : Nat) (r : Reading := .exercise)
    (v : Illustration := .independent) (u : Moment := ⟨7,1⟩) :=
  Rent.list a (moved p) r v u

theorem rentCase :
    run sent 0=[] ∧ run sent 1=[(5,5,0,5)] ∧ run sent 1 .exercise .nested=[(5,0,5,10)] ∧
    run {sent with damage:=true} 1 .exercise .nested=[(5,5,0,5)] ∧
    run s 1=[(5,0,5,10)] ∧ run s 1 .automatic=[(5,5,0,5)] ∧
    run sent 1 .exercise .independent ⟨7,0⟩=[(5,0,5,10)] ∧
    run sent 1 .automatic .independent ⟨7,0⟩=[(5,5,0,5)] ∧
    run {sent with order:=some {order with debt:=7}} 1=[(5,0,5,10)] ∧
    run {sent with rent:=6} 1=[] ∧
    run {sent with wire:={sent.wire with payer:=1}} 1=[] ∧
    run {sent with terms:={rent with pact:={rent.pact with debt:=7}}} 1=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Reserve.Prospect.Trial
