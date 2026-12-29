import Dogma.SameAssetSequenceProof
set_option autoImplicit false
namespace Dogma.Reserve.SameAsset.Sequence.Trials
open Refunds (Case)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def issue : Thing := .bonds 51
def last : Moment := ⟨10,0⟩
def next : Moment := ⟨10,1⟩
def need : Need := ⟨22,issue⟩
def contract : Pact := ⟨true,31,11,22,issue,71,81,last⟩
def x (n := 14) : Case :=
  ⟨.automatic,.independent,⟨contract,⟨31,11,22,issue,⟨1,1⟩,20⟩,
   ⟨71,11,22,issue,n,.delivery⟩,⟨2,1⟩,true,⟨31,81,last⟩,none⟩,none,.none⟩
def credit : Item Steps.Credit := ⟨90,31,⟨1,1⟩,⟨11,22,20,issue,true⟩⟩
def reduce : Steps.Entry := ⟨100,31,⟨3,1⟩,.event 88⟩
def sent (a := issue) (n := 6) (u := 101) (dest := 11) : Steps.Entry :=
  ⟨u,31,⟨3,2⟩,.money 88 ⟨22,dest,n,a,true⟩⟩
def change : Steps.Policy
  | 88 => some ⟨31,⟨1,0⟩,88,6,.free⟩
  | 89 => some ⟨31,⟨1,0⟩,89,7,.replenish⟩
  | _ => none
def paper (es := [reduce,sent]) (n := 14) : History :=
  ⟨x n,credit,change,es,⟨3,2⟩,[],last⟩
def summary (h : History) := (close h need).map fun q =>
  (q.2.account.detail.used,q.1.freed+q.2.account.paid,q.2.account.remaining)
def receipt (id n : Nat) : Item Refunds.Receipt := ⟨id,31,next,⟨71,22,11,issue,n,true⟩⟩


def beforeUse (giveBack : Bool) : Obligations.SecurityPayment.File Nat Nat :=
  let terms : Obligations.SecurityPayment.Terms Nat Nat :=
    {id := 31,giver := 11,holder := 22,asset := issue,starts := ⟨1,0⟩,initial := 20,
     rules := [{debt := 71,condition := 81}],firstOutside := some ⟨10,1⟩,changes := [(88,.releaseUpTo 6)]}
  let steps : List (Obligations.SecurityPayment.Entry Nat Nat) :=
    if giveBack then [⟨31,100,⟨3,1⟩,.fact 88⟩,⟨31,101,⟨3,2⟩,.receipt ⟨22,11,issue,6,.giveBack⟩⟩] else []
  ⟨terms,[⟨31,90,⟨1,1⟩,.receipt ⟨11,22,issue,20,.fund⟩⟩,⟨31,99,⟨2,1⟩,.arises x.file.due⟩] ++
    steps ++ [⟨31,102,⟨10,0⟩,.fact 81⟩]⟩
def previous (released : Bool) :=
  match (beforeUse released).atTime ⟨10,0⟩ with
  | .ok s => some (s.fund.used,s.fund.returned,s.fund.toReturn)
  | .error _ => none

theorem repeated :
    previous false=some (14,0,6) ∧ previous true=some (14,6,0) ∧
    summary (paper [])=previous false ∧ summary paper=previous true ∧
    assess x [{receipt 101 6 with time:=⟨3,2⟩}] last need=none ∧
    (close (paper [reduce,sent] 15) need).map (fun r => (r.2.obtained,r.2.shortfall))=some (14,1) ∧
    summary (paper [] 20)=some (20,0,0) := by
  repeat' first | apply And.intro | rfl

def twice (key : Nat) :=
  {paper [reduce,sent] 13 with finalReturns:=[receipt key 1],seen:=next}

theorem noAlias :
    summary (paper [reduce,sent (.bonds 52)])=none ∧
    summary (paper [reduce,sent issue 5])=none ∧
    summary (paper [reduce,sent issue 6 90])=none ∧
    summary (paper [reduce,sent issue 6 101 12])=none ∧
    summary (paper [reduce])=none ∧
    summary (paper [sent])=none ∧
    summary (paper [reduce,sent,sent])=none ∧
    summary (twice 101)=none ∧ summary (twice 90)=none ∧
    summary (twice 111)=some (13,7,0) := by
  repeat' first | apply And.intro | rfl

def raiseAgain := {paper with transfers:=[reduce,sent,⟨102,31,⟨4,1⟩,.event 89⟩,
  ⟨103,31,⟨4,2⟩,.money 89 ⟨11,22,7,issue,true⟩⟩],untilChange:=⟨4,2⟩}
theorem restored :
    summary raiseAgain = some (14,6,7) ∧
    (close (asAsset raiseAgain (.shares 77)) ⟨22,.shares 77⟩)=close raiseAgain need ∧
    (close (asAsset raiseAgain (.goods 71)) ⟨22,.goods 71⟩)=close raiseAgain need ∧
    (close raiseAgain ⟨22,.bonds 52⟩).map (fun r => r.2.obtained)=some 0 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Dogma.Reserve.SameAsset.Sequence.Trials
