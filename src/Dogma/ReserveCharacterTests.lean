import Dogma.ReserveCharacter
import Dogma.EarnestRightTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Reserve.Character



structure Rival where
  fund : Deal
  object : Thing
  against : Person
  creditor : Person
  units : Nat
  admittedClaim : Bool

def partOf (s : Pact) (f : Wire) (t : Moment) (c : Rival) :=
  match ordinary s f t with
  | none => none
  | some (owner,_,_,_,_) =>
    if c.fund==s.deal && c.object==s.asset && c.creditor != c.against &&
      c.admittedClaim && c.against==owner then some (min c.units f.sent)
    else some 0

theorem onlyOwner (s f t c n) (pos : 0<n) :
    partOf s f t c=some n ↔
    given s f t=true ∧ c.fund=s.deal ∧ c.object=s.asset ∧
    c.creditor≠c.against ∧ c.admittedClaim=true ∧ c.against=s.holder ∧
    min c.units f.sent=n := by
  cases k : given s f t <;>
    simp [partOf,ordinary,k,Ne.symm (Nat.ne_of_gt pos),and_assoc]
  split
  · rename_i h
    obtain ⟨a,b,u,g,v⟩ := h
    exact ⟨fun m => ⟨a,b,u,g,v,Option.some.inj m⟩,
      fun ⟨_,_,_,_,_,m⟩ => congrArg some m⟩
  · rename_i h
    exact iff_of_false (by simp;omega) (fun ⟨a,b,v,d,m,_⟩ => h ⟨a,b,v,d,m⟩)

theorem debtor (s f t c) (h : given s f t=true) (target : c.against=s.giver) :
    partOf s f t c=some 0 := by
  have diff := ((given_iff ..).mp h).2.1
  simp [partOf,ordinary,h,target,diff]

namespace Example
open Earnest.Paper.Example (basket)
open Earnest.Right.Example (seller cut)
def deposit : Pact := ⟨true,7,1,2,.money 1,14,5,⟨8,6⟩⟩
def paid : Wire := ⟨7,1,2,.money 1,⟨1,3⟩,10⟩
def sample : File := ⟨deposit,paid,⟨14,1,2,.money 1,8,.loss⟩,⟨8,2⟩,true,⟨7,6,⟨8,3⟩⟩,none⟩
def run (r : Reason) (f : File) :=
  compare r basket f 1 seller cut cut none

theorem opposite :
    run .saleDeposit sample=some ⟨90,0,10,10⟩ ∧
    run .securityFund sample=some ⟨100,0,10,0⟩ ∧
    run .securityFund {sample with trigger:={sample.trigger with event:=5}}=some ⟨100,8,2,0⟩ ∧
    run .securityFund {sample with due:={sample.due with debtor:=2,creditor:=1}}=none ∧
    run .securityFund {sample with funding:={paid with sent:=11}}=none ∧
    run .saleDeposit {sample with funding:={paid with payer:=2}}=none ∧
    run .securityFund {sample with pact:={deposit with agreed:=false}}=none := by
  repeat' first | apply And.intro | rfl

def rival : Rival := ⟨7,.money 1,1,4,8,true⟩
def size (c : Rival) := partOf deposit paid ⟨1,3⟩ c
theorem estate :
    size rival=some 0 ∧ size {rival with against:=2}=some 8 ∧
    size {rival with against:=2,object:=.money 2}=some 0 ∧
    size {rival with against:=2,units:=11}=some 10 ∧
    partOf deposit paid ⟨1,2⟩ rival=none := by
  repeat' first | apply And.intro | rfl
end Example
end Dogma.Reserve.Character
