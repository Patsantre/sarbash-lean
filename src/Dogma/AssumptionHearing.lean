import Dogma.MeansDocket
import Dogma.AssumptionSecondary
set_option autoImplicit false
namespace Dogma.Assumption.Later
open Secondary Secondary.Means Secondary.Means.Instant




theorem sameDemand (a : Docket) (c p v b n moment due t amount s)
    (r : a.relation=changed b n moment) (d : a.facts.principal.term=.on due)
    (status : Word.choose .context c p = some [.secondary])
    (checked : hear a t=some amount) :
    seek c p v b n moment due t a.history s =
      (if supports b s then review v a.history.request.uid b.units 0 amount b.units t s else none) := by
  obtain ⟨u,e,g,_,_,early,act,_,_,_,source,proper,ok,z⟩ := (hear_iff ..).mp checked
  have eq := Offset.Term.on.inj (e.symm.trans d)
  subst u
  rw [r] at early source proper
  rw [g,r] at act
  have q : moment.through a.history.request.time=true := early
  have y : b.conduct=.doAct := act
  have entry : prelim .citation .receipt (changed b n moment) due t
      (some (visibleHistory a.history t))=some amount :=
    (prelim_iff ..).mpr (.inr ⟨_,rfl,source,proper,ok,z⟩)
  simp only [seek,status,q,y,true_and,if_true,assess,entry]
  split <;> rfl

theorem nominated (a : Docket) (c p v b n moment due t amount s z)
    (r : a.relation=changed b n moment) (d : a.facts.principal.term=.on due)
    (status : Word.choose .context c p = some [.secondary])
    (checked : hear a t=some amount)
    (ok : seek c p v b n moment due t a.history s=some z) :
    z.eligible=amount ∧ z.debt=b.units := by
  rw [sameDemand a c p v b n moment due t amount s r d status checked] at ok
  split at ok
  · obtain ⟨_,_,_,_,x,_,_,h,e,_⟩ := (review_iff ..).mp ok
    exact ⟨e,h.trans x⟩
  contradiction
end Dogma.Assumption.Later
