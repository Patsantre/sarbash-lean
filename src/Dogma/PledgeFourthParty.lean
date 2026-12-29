import Dogma.PledgeSuccessor
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current
open Denial Promise

open Inheritance.File
theorem heirTitle (i e v s t z) (ok : inheritance i e v s t=some z) :
    Mortal.acquire (original i.file e) e.accepted t e.known true=some z.title ∧
    z.title=inherited i.file e ∧ z.collectible=available i e ∧
    z.beforeRefusal=Inheritance.own i.file i.data t ∧
    z.why=refusedAt i (heir e) v s t := by
  obtain ⟨⟨⟨_,a,b,_⟩,_,_,_,c,_⟩,rfl⟩ := (heritage ..).mp ok
  refine ⟨?_,rfl,rfl,(survives _ _ t a b).2,rfl⟩
  apply ((Principal.inherited_iff ..).mpr ⟨c,?_⟩).2
  simp [Principal.heirDebt,Principal.unpaid,original,volume,assessment,recipient,heir]

theorem deceasedExcluded (i e v s t z r)
    (ok : inheritance i e v s t=some z) (done : z.why=some r) :
    ∃ o, i.offer=some o ∧ o.request.offered.what.giver≠e.death.who ∧
      (o.request.offered.what.giver=e.accepted.heir ∨ o.request.offered.what.giver=i.file.payment.i.surety) := by
  obtain ⟨⟨⟨_,⟨⟨ne,_⟩,same,_⟩,_⟩,_,_,_,⟨_,_,who,_,_,_,⟨_,_,h,_⟩,_⟩,_⟩,rfl⟩ :=
    (heritage ..).mp ok
  obtain ⟨o,y,k⟩ := properParty i (heir e) v s t r done
  refine ⟨o,y,?_,k⟩
  rcases k with k|k
  · exact k.symm ▸ h
  · intro q
    exact ne (same.symm.trans (who.trans (q.symm.trans k)))

theorem discharged (i e v s t z r)
    (ok : inheritance i e v s t=some z) (done : z.why=some r) :
    z.claim=none ∧ z.title.units=i.file.payment.primary.b.units ∧
    z.collectible=min z.title.units (e.accepted.value-e.accepted.consumed) := by
  refine ⟨by simp [Status.claim,done],?_⟩
  obtain ⟨_,rfl⟩ := (heritage ..).mp ok
  exact ⟨rfl,rfl⟩
end Dogma.Personal.Transfer.Collateral.Damage.Current
