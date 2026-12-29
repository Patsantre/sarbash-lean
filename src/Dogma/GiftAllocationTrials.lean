import Dogma.GiftAllocationRead
import Dogma.GiftProposalTests




set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 9000000
namespace Dogma.Repeat.GiftProposal.Partition.Trials
open GiftProposal.Tests
open Immediate.SeriesLink
open Inbox.Bases.SecondLook.Trials (back)
open Inbox.Only.Cases (piece)

def onPaper (n : Nat) := reserve (single 0 64 [back n 20 999 31] .filing1239 true (some 1030))
def one (filed low high : Nat) : List (List (Option Line)) :=
  [[some ⟨20,2,1,filed,⟨low,high⟩⟩]]

theorem hidden :
    branches shorter keep60=one 64 4 5 ∧
    branches shorter none=one 64 64 64 ∧
    branches (onPaper 3) keep60=one 64 1 2 ∧
    branches (onPaper 4) keep60=one 64 0 1 ∧
    branches (onPaper 5) keep60=one 64 0 0 ∧
    branches (onPaper 6) keep60=[] := by
  repeat' first | apply And.intro | rfl

theorem receipt :
    branches (single 65 64 [] .receipt1238 true (some 1030)) keep60=one 65 5 5 ∧
    branches (single 65) keep60=one 65 5 5 ∧
    branches r60 none=one 65 5 5 ∧
    branches (single 64) keep60=[[none]] ∧
    branches (single 0) keep60=[[none]] := by
  repeat' first | apply And.intro | rfl

theorem extremes :
    Feasible 65 64 60 0 4 ∧ Feasible 65 64 60 0 5 ∧
    ¬Feasible 65 64 60 0 3 ∧ ¬Feasible 65 64 60 0 6 ∧
    ¬Feasible 65 64 60 3 3 ∧ ¬Feasible 65 64 60 5 1 :=
  ⟨⟨60,0,1,rfl,rfl,rfl⟩,⟨59,1,0,rfl,rfl,rfl⟩,
    by rw [feasible_iff]; decide,by rw [feasible_iff]; decide,
    by rw [feasible_iff]; decide,by rw [feasible_iff]; decide⟩

theorem oldUpper :
    permits shorter keep60 [piece 5]=true ∧
    permits (onPaper 3) keep60 [piece 2]=true ∧
    permits (onPaper 3) keep60 [piece 3]=false ∧
    permits (onPaper 5) keep60 [piece 1]=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.GiftProposal.Partition.Trials
