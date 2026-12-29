import Dogma.TransferAdditions
import Dogma.PledgeTrials
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 22000
namespace Dogma.Personal.Transfer.Supplement.Tests
open Collateral Exceptions

def full : Case := ⟨.literal,large,⟨100,10,0,0,0⟩,⟨100,10,0,0,0⟩,[],whenPaid⟩
def one : Cost := ⟨17,5,2,whenPaid,5,2,.yes,.yes,.yes⟩
def two := {one with uid:=18,amount:=8,recovered:=1,causedByDefault:=.no}
def demand (n : Nat) : Account :=
  ⟨made large,⟨100,5,0,2,whenPaid⟩,.known 110,.known n⟩
def extra (n : Nat) : Case :=
  let e := large.paid.delivery
  {full with payment:={large with
    paid:={large.paid with delivery:={e with what:={e.what with units:=n}}}}}
def view (ps : List Cost) (b:=full) (v:=Measure.applied) (c:=Cause.answerForAnother) :=
  reply b v c ps

theorem history :
    view [one]=.calculated (demand 3) ∧
    view [one,two]=.calculated (demand 10) ∧
    view [two,one] full .applied .defaultByDebtor=.calculated (demand 3) ∧
    view [{one with recovered:=5}]=.calculated (demand 0) ∧
    view [one] (extra 113)=.calculated (demand 3) ∧
    view [one] (extra 113) .literalCash=.calculated {demand 3 with baseForInterest:=.known 113} ∧
    view [one] (extra 109)=.defective ∧
    view [one] {full with paid:=⟨110,0,0,0,0⟩}=.defective ∧
    view [one] {full with paid:=⟨99,11,0,0,0⟩}=.defective ∧
    view [one] {full with payment:={large with i:={large.i with covers:=fun _ => false}}}=.defective := by
  repeat' first | apply And.intro | rfl

def need := Reply.calculated {demand 3 with otherLoss:=.factsOpen}
theorem unknown :
    view [one,one]=need ∧ view [{one with recovered:=6}]=need ∧
    view [{one with occurred:=⟨2,2⟩}]=need ∧ view [{one with payment:=6}]=need ∧
    view [{one with borneBy:=1}]=need ∧ view [{one with established:=.unknown}]=need ∧
    view [{one with causedByCover:=.conflict}]=need ∧
    view [{one with causedByCover:=.no}]=.calculated (demand 0) ∧
    view [one] {full with clauses:=[pd .interest]}=
      .calculated {demand 3 with baseForInterest:=.removed} ∧
    view [one] {full with clauses:=[{pd .interest with effective:=.unknown}]}=
      .calculated {demand 3 with baseForInterest:=.unclearClause} ∧
    view [one] {full with clauses:=[pd .title]}=.removedTitle ∧
    view [one] {full with clauses:=[{pd .title with effective:=.unknown}]}=.unsettledTitle := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Supplement.Tests
