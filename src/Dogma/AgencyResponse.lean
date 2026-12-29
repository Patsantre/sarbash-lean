import Dogma.AgencyForeign
import Dogma.OfferOutcome
set_option autoImplicit false
namespace Dogma.Agency.Other
open Actor Foreign Foreign.PersonalOffer

def hearing (f : Recipient.File) (v : Reading) (t : Tender) (d : Moment) (xs : List (Item Response)) :=
  if gate f t then judge v (mapped t) d xs else none

theorem heard (f v t d xs z) : hearing f v t d xs=some z ↔
    Linked f t ∧ Established v (mapped t) ∧ available t d xs=true ∧
      ∃ c,single (given t d xs)=some c ∧ result v (mapped t) c=z := by
  have u : available (mapped t) d xs=available t d xs := rfl
  have w : given (mapped t) d xs=given t d xs := rfl
  cases h : gate f t <;> simp [hearing,←gate_iff,h,record,u,w]

theorem unasked (v t) (h : Established v t) (q : ¬Commissioned t.frame)
    (s) (p : s∈t.selectPerson) :
    exposed v t=[t.frame.proposal.what.giver] ∧
    must v t=false ∧ Choice.accept∈options v t ∧ Choice.decline∈options v t := by
  have w := (decline ..).mpr ⟨h,s,p⟩
  exact ⟨by simp [exposed,w,assigned_iff,q],personal v t s p,(accept ..).mpr h,w⟩

theorem personalReply (f v t d xs z) (e : hearing f v t d xs=some z)
    (s) (a : s∈t.selectPerson) :
    duty f v t=some false ∧
    (z.seen=some .decline → z.due=some t.frame.principal.answer ∧ z.authorized=some true) ∧
    (z.seen=some .accept → z.due=Verification.stillOwed t.frame.principal
      (settle t.frame.principal.units t.frame.proposal.what.units) ∧ z.authorized=some true) := by
  have l := (gate_iff ..).mpr ((heard ..).mp e).1
  simp only [hearing,l,if_true] at e
  refine ⟨by simp [duty,l,personal v (mapped t) s a],?_,accepted v (mapped t) d xs z e⟩
  intro b
  have k := refusal v (mapped t) d xs z e b
  exact ⟨k.1,k.2.mpr ⟨s,a⟩⟩

end Dogma.Agency.Other
