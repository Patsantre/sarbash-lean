import Dogma.PriorPieceEffect
import Dogma.PriorRecipientTests
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 2300000
namespace Dogma.Timing.Fixed.Other.Prior.Piece.Tests
open Prior.Tests (via pay old68 response receive changed through68)

def tender (n part : Nat) :=
  let d := via (pay 61 3 30 68 n) old68
  {d with offer:={d.offer with partRules:=[⟨.terms,7,some 5,some part⟩]}}
def proposal := tender 59 59
def review (q : Route) (a := Reply.refused) (power := true) :=
  evaluate .author .listed q (response q a power)
def yes (q : Route) (r s : Bool) (n : Nat) : List Result :=
  [⟨q.raw.proposal,.order,r,s,n⟩]

theorem repeated :
    Prior.Tests.check proposal = [] ∧ due proposal = 60 ∧
    review proposal = yes proposal false true 60 ∧
    review proposal .waiting = yes proposal false false 60 ∧
    review proposal .received = yes proposal true false 1 ∧
    review (tender 1 1) .received = yes (tender 1 1) true false 59 ∧
    review through68 .received = Prior.Tests.check through68 .received ∧
    review through68 = yes through68 false true 60 := by
  repeat' first | apply And.intro | rfl

theorem restrictions :
    review (tender 59 58) = [] ∧
    review {proposal with offer:={proposal.offer with partRules:=[]}} = [] ∧
    review {proposal with offer:={proposal.offer with divisible:=false}} = [] ∧
    review {proposal with offer:={proposal.offer with allTogether:=true}} = [] ∧
    review (tender 0 0) = [] ∧ review (tender 61 61) = [] ∧
    review (tender 100 100) = [] ∧ review proposal .refused false = [] ∧
    review {proposal with person:={proposal.person with mandates:=[changed]}} = [] ∧
    review {proposal with raw:={proposal.raw with complete:=false}} = [] ∧
    review {proposal with raw:={proposal.raw with whereAt:=2}} = [] ∧
    review {proposal with term:={proposal.term with span:=.days 6 7}} = [] := by
  repeat' first | apply And.intro | rfl

theorem scope :
    DefaultTime.Mora (atReply (focus proposal) (span proposal) .refused) ∧
    ¬DefaultTime.Mora (atReply (focus proposal) (span proposal) .waiting) := by
  let z : Result := ⟨proposal.raw.proposal,.order,false,true,60⟩
  let u : Result := ⟨proposal.raw.proposal,.order,false,false,60⟩
  have e : smaller proposal := by decide
  have a : z ∈ review proposal := List.Mem.head _
  have b : u ∈ review proposal .waiting := List.Mem.head _
  exact ⟨(late_iff e a).2.mp rfl,fun c => Bool.false_ne_true ((late_iff e b).2.mpr c)⟩

end Dogma.Timing.Fixed.Other.Prior.Piece.Tests
