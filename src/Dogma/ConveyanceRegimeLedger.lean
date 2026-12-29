import Dogma.ConveyanceRegimeTests
set_option autoImplicit false
namespace Dogma.Cession.Regime
open Exchange




theorem priceTogether {p h d} (ok : evaluate p h=.ok d) (b) :
    d.priceClaim=some b ↔ d.dueByTerms=some b ∧
      ∃ t s, d.progress=.assessed t (.acquired s) := by
  simp only [price_iff ok,dueByTerms_iff ok,acquired_iff ok,and_comm]

theorem distinctClaim {p h d who against n loss} (ok : evaluate p h=.ok d)
    (recovers : d.recourse=some (who,against,.due n loss)) :
    d.originalClaim=none ∧ d.priceClaim=none := by
  obtain ⟨_,_,_,_,review,_⟩ := (recourse_iff ok ..).mp recovers
  have missing : ¬ ∃ u s, Acquired d.agreement h u s := by
    rintro ⟨_,_,_,acq,_⟩
    have e := review.2.2.2.2.symm.trans acq.2.2.2.2
    cases e
  constructor
  · cases e : d.originalClaim
    · rfl
    · exact (missing ((original_iff ok _).mp e).1).elim
  · cases e : d.priceClaim
    · rfl
    · exact (missing ((price_iff ok _).mp e).1).elim

theorem stillOnSheet {p h d who against n loss b} (ok : evaluate p h=.ok d)
    (recovers : d.recourse=some (who,against,.due n loss))
    (balance : d.dueByTerms=some b) :
    ∃ k a u, d.agreement.offer=.sale k a u ∧ b.debtor=who ∧
      b.creditor=against ∧ b.object=.money k ∧ n+b.units=a := by
  obtain ⟨rfl,rfl,_,_,_,_,paid,_⟩ := (recourse_iff ok ..).mp recovers
  obtain ⟨k,a,u,v,sale,_,receipt,le,rfl⟩ := (dueByTerms_iff ok _).mp balance
  refine ⟨k,a,u,sale,rfl,rfl,rfl,?_⟩
  rcases paid with ⟨gift,_⟩ | ⟨l,m,w,purchase,cash⟩
  · rw [sale] at gift;contradiction
  · rw [sale] at purchase
    cases purchase
    have same := ((received_iff ..).mpr cash).symm.trans ((received_iff ..).mpr receipt)
    change n+(a-v)=a
    omega

namespace Trials
def side (d : Decision) :=
  (d.dueByTerms.map Bond.units,d.priceClaim.map Bond.units,d.recourse)
theorem oneLedger :
    observe sale instalment side=some (some 40,some 40,none) ∧
    observe sale broken side=some (some 40,none,some (6,3,.due 20 0)) ∧
    observe sale {broken with review:={broken.review with failure:=.unknown}} side=
      some (some 40,none,none) ∧
    observe sale {broken with review:={broken.review with failure:=.conflict}} side=
      some (some 40,none,none) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Cession.Regime
