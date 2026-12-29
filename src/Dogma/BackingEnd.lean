import Dogma.BackingCarry
set_option autoImplicit false
namespace Dogma.Backing.Carry
open Obligations.Security

inductive State where | follows | released | carried | independent
  deriving DecidableEq, Repr

def status (a : File) (ended : Bool) :=
  if a.main.method=.independentGuarantee then State.independent else
  if !ended then .follows else if continueWith a then .carried else .released

theorem termination (a : File) (x : Bool) :
    status a x=.released ↔ a.main.method≠.independentGuarantee ∧
      x=true ∧ continueWith a=false := by
  by_cases h : a.main.method=.independentGuarantee <;>
    cases v : continueWith a <;> cases x <;> simp [status,h,v]

theorem stopped (p : Debt) (i : Paper) (no : p.balance=0) :
    (∀ b n, i.backing p ≠ .accessory b n) ∧
      (i.backing p=.independentTerms ↔ Current i p ∧ i.method=.independentGuarantee) := by
  refine ⟨?_,Backing.independent i p⟩
  intro b n h
  obtain ⟨_,_,_,k,m⟩ := (accessory ..).mp h
  have u := m.1
  omega

namespace Tests
open Forms
def agreement : Source := ⟨true,false,true,false⟩
def statute : Source := ⟨false,true,false,true⟩
def empty : Source := ⟨false,false,true,false⟩
def lease : File :=
  ⟨relation .securityPayment,{advance with key:=8,object:=.work 38,units:=1},
    10,8,agreement,true,⟨3,1⟩,100⟩
def damages : Loss := ⟨8,17,20,10,⟨5,2⟩,true,60⟩
def check (a : File) (x := damages) (done := true) (t := Moment.mk 6 1) :=
  (accounts a x t done).map fun z => (z.creditedToLoss,z.held,z.refundable,z.lossClaim.isSome)
def special := {lease with main:=relation .securityPayment 11,providerKey:=11}
def stage (a : File) (t : Nat) (s : RepairStatus) :=
  let z := (newPlan a).accounts t s
  (z.rentClaim.isSome,z.repairDuty.isSome,z.held,z.refundable)

theorem repairs :
    check lease=some (60,0,40,false) ∧ check lease damages false=some (60,40,0,false) ∧
    check {lease with source:=empty}=some (0,0,100,true) ∧
    check {lease with source:=statute}=some (60,0,40,false) ∧
    check lease {damages with amount:=180}=some (100,0,0,true) ∧
    check lease {damages with amount:=0}=some (0,0,100,false) ∧
    check lease {damages with work:=7}=none ∧ check lease {damages with deal:=29}=none ∧
    check lease {damages with caused:=false}=none ∧
    check lease damages false ⟨5,1⟩=none ∧
    check {lease with next:={lease.next with creditor:=3}}=none ∧
    check {special with source:={agreement with providerAssented:=false}}=none ∧
    continueWith special=true ∧ check special=none ∧
    check {special with providerKey:=10}=none ∧
    stage lease 2 .pending=(true,false,100,0) ∧
    stage lease 4 .pending=(false,true,100,0) ∧
    stage lease 6 .accepted=(false,false,0,100) ∧
    status {lease with source:=empty} true=.released ∧ status lease true=.carried ∧
    status lease false=.follows ∧
    status {lease with main:=relation .independentGuarantee 11} true=.independent := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Backing.Carry
