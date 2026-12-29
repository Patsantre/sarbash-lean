import Dogma.CreditorIncident
import Dogma.CreditorWindowTests
import Dogma.ReceiverDatesTests
set_option autoImplicit false
set_option maxHeartbeats 6700000
namespace Dogma.Redress.Cooperate.Episode.Tests
open Delay.Trials (history barrier sale)
open Cooperate.Trials (out proof)
open Fault.Trials (day)
open Receiver.Tests (inquiry owner)

def event (s : Nat) : DefaultTime.Block := ⟨1,0,4,3,day s,some (day 4),.omission .terms true⟩
def obstruction (s : Nat) : Occurrence := ⟨66,event s,barrier 1 s 4,0⟩
def record (s : Nat) : DefaultTime.Case := ⟨sale,[],day 4,[],[event s],true,true⟩
def finding : Fault.Finding := ⟨⟨2,9⟩,.yes⟩
def loss := {out 4 with units:=47,atTime:=day 6}
def defence := proof finding []
def account (s : Nat) : Account := ⟨subject (obstruction s),defence,loss⟩
def byTime (s : Nat) := (recover .all (history 1 2 4) 0 (day s) (day 10) defence loss).map Bond.units
def see (s : Nat) (t:=10) (x:=obstruction s) (f:=record s) (a:=account s) :=
  (inspect f (history 1 s 4) x (day t) a).map fun (e,q) =>
    (e,q.map fun (b : Bond) => (b.debtor,b.creditor,b.units))

def after := some (Evidence.yes,some (4,3,47))
def clear := some (Evidence.no,(none : Option (Nat × Nat × Nat)))
theorem fortySeven :
    byTime 2=none ∧ byTime 3=some 47 ∧
    see 2=clear ∧ see 3 7=some (.unknown,none) ∧ see 3 8=after ∧ see 3=after ∧
    see 2 10 {obstruction 2 with event:=event 3}=none ∧
    see 2 10 (obstruction 2) (record 2) (account 3)=none ∧
    see 3 10 (obstruction 3) (record 3) (account 2)=none ∧
    see 3 10 {obstruction 3 with id:=39}=none ∧
    see 3 10 (obstruction 3) {record 3 with readyWithHelp:=false}=none ∧
    see 3 10 (obstruction 3) {record 3 with blocked:=[]}=none ∧
    see 3 10 (obstruction 3) (record 3) {account 3 with loss:={loss with linked:=false}}=some (.yes,none) ∧
    see 3 10 (obstruction 3) (record 3) {account 3 with defence:=proof ⟨day 3,.yes⟩ []}=clear := by
  repeat' first | apply And.intro | rfl

def request (s : Nat) :=
  let i := subject (obstruction s)
  {inquiry [] with issue:=i,owner:={owner with subject:=i,acts:=⟨finding,finding⟩}}
def actual (s : Nat) (d : Nat) :=
  (review (record s) (history 1 s 4) (obstruction s) (day 10) (request d) loss).map
    fun (_,e,u) => (e,u.map fun (b : Bond) => (b.debtor,b.creditor,b.units))

def refusal : DefaultTime.Block :=
  {DefaultTime.missing with response:=.refusal DefaultTime.offered true}
def offer := {DefaultTime.base with blocked:=[refusal]}
def obstructionAt (b : DefaultTime.Block) : Occurrence :=
  ⟨81,b,⟨offer.claim,⟨0,100⟩,refusal.fromTime,day 8,true,false⟩,10⟩
def present (b : DefaultTime.Block) :=
  verified {offer with blocked:=[b]} ⟨offer.claim,day 3,[],[(obstructionAt b).span]⟩
    (obstructionAt b) (day 10)

theorem actualSource :
    actual 2 2=clear ∧ actual 3 3=after ∧ actual 2 3=none ∧ actual 3 2=none ∧
    present refusal=true ∧
    present {refusal with fromTime:=⟨5,4⟩}=false ∧
    present {refusal with response:=.refusal DefaultTime.offered false}=false ∧
    present {refusal with response:=.refusal {DefaultTime.offered with place:=2} true}=false ∧
    present {refusal with cured:=some (day 7)}=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Cooperate.Episode.Tests
