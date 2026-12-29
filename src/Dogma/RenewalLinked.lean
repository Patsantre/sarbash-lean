import Dogma.RenewalLimit
set_option autoImplicit false
namespace Dogma.Renewal.Security
open Rent




namespace Transfer
def event (x : Item Delivery) : Cession.Event :=
  let m := {Cession.Trials.m with id:=14,date:=x.time}
  ⟨m,.expense (.surety (Cession.Trials.claim 100000).b 6) ⟨14,x,x.what.units⟩,some x.time⟩

def previous (x : Item Delivery) :=
  Cession.change (Cession.Trials.claim 100000) (event x) due true

def one (x : Item Delivery) (xs : List Assent) := do
  if !(x.time.earlier due) || x.what.units>50000 then none else
  let z ← previous x
  let ans := bank z.prior.b.units xs x.what.units
  return (z.prior.b.units,z.acquired.b.creditor,z.acquired.b.units,ans)

def pay (n : Nat) : Item Delivery := ⟨7,17,⟨8,0⟩,⟨7,6,3,.money 1,n⟩⟩

theorem samePayment (x s) (h : previous x=some s) (b : x.what.units≤50000) :
    s.prior.b.units+x.what.units=100000 ∧ s.acquired.b.units=x.what.units ∧
    s.acquired.b.creditor=6 ∧ x.what.giver=6 ∧ x.what.recipient=3 ∧ x.what.forKey=7 := by
  obtain ⟨_,_,_,_,_,⟨_,v,_⟩,_,_,a⟩ := (Cession.change_iff ..).mp h
  have u : s.acquired.b.units=x.what.units := by
    rw [a.2.1]
    change min 100000 x.what.units=x.what.units
    omega
  have z := (Cession.remains _ _ _ _ a (Cession.ceiling _ _)).1
  rw [u,Nat.add_comm] at z
  exact ⟨z,u,by rw [a.2.1];rfl,v.2.2.2.2.1,v.2.2.2.2.2.1,v.2.2.2.1⟩

theorem notTwice :
    one (pay 20000) [signed true due true]=some (80000,6,20000,[1,30000,0,0]) ∧
    one (pay 50000) [signed true due true]=some (50000,6,50000,[1,0,0,0]) ∧
    one (pay 50000) []=some (50000,6,50000,[0,0,0,0]) ∧
    one paid []=none ∧ one {pay 20000 with time:=due} []=none ∧
    one (pay 50001) []=none ∧ one {pay 20000 with what:={paid.what with giver:=9}} []=none ∧
    trial true true 10 true 50000=[1,0,0,0] ∧ trial true true 11 true 20000=[0,0,0,0] := by
  repeat' first | apply And.intro | rfl
end Transfer

namespace Tests
def x := atSigning true true
def noBank := file x []
def deed := signed true due true
def own (carry : Bool) : File := ⟨linked x .penalty 2 11 3000,carry,[],.ordinary⟩
def inquiry (f : File) (v := Parties.signatories) :=
  effectAt v .strict x due f

theorem pairOrAll :
    inquiry (own true)=.linked ∧ inquiry (own false)=.released ∧
    inquiry noBank=.released ∧ inquiry noBank .pairAlone=.linked ∧
    inquiry (collateral x [deed])=.released ∧
    inquiry (collateral x [{deed with who:=9,id:=15}])=.released ∧
    inquiry (collateral x [{deed with who:=9,id:=15,method:=.pledge,limit:=60000}])=.linked ∧
    inquiry (file x [deed])=.linked ∧
    inquiry (file x [{deed with starts:=⟨10,1⟩}])=.released ∧
    inquiry (file x [{deed with creditor:=4}])=.released ∧
    inquiry {noBank with otherRule:=.keep}=.linked ∧
    inquiry {noBank with otherRule:=.openQuestion}=.uncertain ∧
    inquiry {own true with otherRule:=.endIt}=.released ∧
    inquiry {noBank with item:=linked x .independentGuarantee 6 14 50000}=.independent ∧
    inquiry {noBank with item:=linked Trials.service .surety 6 14 50000}=.outside ∧
    effectAt .signatories .strict Trials.byTime Trials.cut (file Trials.byTime [])=.unchanged ∧
    effectAt .signatories .broad Trials.byTime Trials.cut (file Trials.byTime [])=.released := by
  repeat' first | apply And.intro | rfl

def fund (b : Bool) : File := ⟨linked x .securityPayment 2 75 100,b,[],.ordinary⟩
def damages : Backing.Carry.Loss := ⟨8,17,3,2,⟨11,0⟩,true,60⟩
def held (b : Bool) :=
  (document .signatories .strict x ⟨11,1⟩ (fund b)).bind fun a =>
    Backing.Carry.Tests.check a damages true ⟨11,1⟩

theorem rentReserve :
    inquiry (fund true)=.linked ∧ held true=some (60,0,40,false) ∧
    inquiry (fund false)=.released ∧ held false=some (0,0,100,true) ∧
    trial true true 8 true 20000=[1,30000,0,0] ∧
    bank 80000 [{deed with old:=11}] 20000=[0,0,0,0] := by
  repeat' first | apply And.intro | rfl
def renewalAt (p : Pact) (f : File) (t := Moment.mk 11 1) :=
  (accounts .signatories .strict p t f damages).map fun z =>
    (z.creditedToLoss,z.refundable)
theorem gate :
    renewalAt x (fund true)=some (60,40) ∧ renewalAt x (fund false)=some (0,100) ∧
    renewalAt {x with fromCreditor:={x.fromCreditor with accepts:=false}} (fund true)=none ∧
    renewalAt {x with first:={x.first with b:={x.first.b with key:=73}}} (fund true)=none ∧
    renewalAt x {fund true with otherRule:=.openQuestion}=none ∧
    renewalAt x (fund true) ⟨9,9⟩=none ∧ renewalAt x (fund true) due=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Renewal.Security
