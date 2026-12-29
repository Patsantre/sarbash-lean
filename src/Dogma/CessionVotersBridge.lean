import Dogma.CessionApprovalTrials
set_option autoImplicit false
namespace Dogma.Cession.Votes.Archive
open Cession.Trials Cession.Ban.Trials Cession.Archive Votes.Trials
open Obligations.ClaimTransfer
def ledger : File Key Person Object :=
  {claim:=Cession.Archive.claim cash,opening:=clock ⟨1,0⟩,completeThrough:=clock today,
   proposal:=proposal m (.agreement true true),terms:={edition:=.book2016}}

def asYes (a : Approval) : Admission.Assent Key Person :=
  ⟨a.transfer.id,(proposal a.transfer (.agreement true true)).move,a.voter,clock a.date,a.waivesCost⟩

def jointCase (members : List Person) (xs : List Approval) : Admission.Case Key Person Object :=
  {ledger:=ledger,group:=.solidary members none,assents:=xs.map asYes,knewMissingFor:=[7,8]}

def check (c : Admission.Case Key Person Object) (t : Moment) :=
  match c.review (clock t) with
  | .ok r => some (r.missingAtTransfer,r.missingAtReview,r.approvalEffect,r.covenantBroken)
  | .error _ => none

theorem dates :
    check (jointCase partners (support 8 1)) ⟨7,0⟩ = some ([7],[7],.challengeable,false) ∧
    check (jointCase partners (support 8 1)) ⟨8,0⟩ = some ([7],[],.ordinary,false) ∧
    roll 0 8 1 ⟨7,0⟩ = [1,0,1,0,2,6] ∧ roll 0 8 1 ⟨8,0⟩ = [1,0,0,0,1,6] := by
  repeat' first | apply And.intro | rfl

theorem repeated :
    check (jointCase [3,7,7] (support 5 0)) today = some ([],[],.ordinary,false) ∧
    voters m (.joint [3,7,7] none) = none := by constructor <;> rfl

def essential (kind : Admission.Identity) (e : Admission.Consequence) (day : Nat) : Admission.Case Key Person Object :=
  {ledger:=ledger,identity:=kind,consequence:=e,assents:=(oneVote day).map asYes,knewMissingFor:=[2]}

theorem contrast :
    check (essential .essential .article173_1 0) today = some ([2],[2],.challengeable,false) ∧
    check (essential .essential .article173_1 6) today = some ([2],[],.ordinary,false) ∧
    check (essential .essential .noTransfer 6) today = some ([2],[],.barsTransfer,false) ∧
    check (essential .unresolved .article173_1 6) today = none ∧
    check (essential .declaredOnly .article173_1 0) today = some ([],[],.ordinary,true) ∧
    check (essential .essential .requiresSpecialRule 0) today = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Votes.Archive
