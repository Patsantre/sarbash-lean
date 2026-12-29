import Dogma.FutureFactory
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
namespace Dogma.Cession.Prospect.Archive
open Obligations.ClaimTransfer Cession.Archive

def description (id : Key) : Future.Description Key Person Object :=
  {selection:=.named id,contract:=some 7,item:=some (.money 1)}

def asset (k p n day : Nat) : Future.Right Key Person Object :=
  {claim:=⟨k,2,p,.money 1,n,true,.ordinary⟩,contract:=7,category:=94,arose:=⟨day,0⟩,
   available:=⟨day,0⟩,exercise:={maturity:=.fixed ⟨20,20,by decide⟩}}

def loan : Future.Deal Key Person Object :=
  {id:=1,assignor:=4,assignee:=6,agreed:=⟨4,2⟩,description:={selection:=.register 91,contract:=some 7}}
def records (fixed known ref : Nat) : Future.Register Key :=
  ⟨⟨12,0⟩,[⟨1,91,ref,⟨fixed,0⟩,⟨known,0⟩⟩],[]⟩
def booking (day seen fixed known ref : Nat) :=
  loan.atTime (asset 3 4 100 7) {register:=records fixed known ref} ⟨day,0⟩ ⟨seen,0⟩
    {terms:={edition:=.book2016}}

def fields (day seen fixed known ref : Nat) : Option (List Nat) :=
  if known < fixed then some [12,0,9,0,0,0] else
  match booking day seen fixed known ref with
  | .error .identityEvidence => some [2,0,0,0]
  | .ok s =>
    match s.stage,s.provenance with
    | .notArisen,.ok [] => some [4,0,0,0]
    | .outsideDescription,.ok [k] => some [3,k.holder,0,0]
    | .identified .futureAtOrigin d,.ok [_,x] => some [1,x.holder,x.units,d.day]
    | _,_ => none
  | _ => none

def purchase (start paid day : Nat) :=
  let a : Future.Deal Key Person Object :=
    {id:=8,assignor:=6,assignee:=9,agreed:=⟨2,0⟩,description:=description 1,clock:=.notBefore ⟨start,0⟩}
  let origin := asset 1 3 100 1
  let v : Move := ⟨5,7,1,2,3,6,⟨5,0⟩⟩
  let f : File Key Person Object :=
    {claim:=origin.claim,opening:=⟨1,0⟩,proposal:=proposal v (.agreement true true),
     terms:={edition:=.book2016},completeThrough:=⟨10,0⟩,
     payments:=[⟨1,20,⟨3,0⟩,.pay ⟨2,3,.money 1,paid,false⟩⟩]}
  a.afterPurchase origin f ⟨⟨10,0⟩,[],[]⟩ ⟨day,0⟩ ⟨10,0⟩ {terms:={edition:=.book2016}}

def chain (day start paid : Nat) : Option (List Nat) := do
  let .ok (_,c) := purchase start paid day | none
  let .ok s := c.atTime ⟨day,0⟩ | none
  let valid := s.stages.filter (fun a => a.finding.passes && decide (0<a.quantity))
  let stamp := match valid with
    | [_,x] => x.proposal.move.effective.day
    | _ => 0
  some [s.account.holder,stamp,s.account.remaining,valid.length]

theorem future :
    fields 6 10 7 10 3 = some [4,0,0,0] ∧
    fields 7 8 7 10 3 = some [2,0,0,0] ∧
    fields 7 10 7 10 3 = some [1,6,100,7] ∧
    fields 7 10 7 10 8 = some [3,4,0,0] ∧
    fields 7 10 8 10 3 = some [2,0,0,0] := by
  repeat' first | apply And.intro | rfl

theorem screen :
    fields 7 10 8 7 3 = some [12,0,9,0,0,0] ∧
    (booking 7 10 8 7 3).map (fun x => x.stage) = .error .identityEvidence ∧
    (booking 6 10 8 7 3).map (fun x => x.stage) = .ok .notArisen := by
  repeat' first | apply And.intro | rfl

theorem resale :
    chain 4 4 20 = some [3,0,80,0] ∧ chain 5 4 20 = some [9,5,80,2] ∧
    chain 5 7 20 = some [6,0,80,1] ∧ chain 7 7 60 = some [9,7,40,2] ∧
    chain 7 7 100 = some [3,0,0,0] := by
  repeat' first | apply And.intro | rfl

theorem priorBound (d : Future.Deal Key Person Object) (r : Future.Right Key Person Object)
    (reg : Future.Register Key) (cut stamp : Moment)
    (h : d.scheduled r reg (clock cut) = .ok (some (clock stamp))) :
    (clock stamp).before r.available=false :=
  Future.scheduledAfterAcquisition d r reg (clock cut) (clock stamp) h
end Dogma.Cession.Prospect.Archive
