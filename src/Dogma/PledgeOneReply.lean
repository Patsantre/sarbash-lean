import Dogma.PledgeRelianceReview
set_option autoImplicit false
set_option maxHeartbeats 11200000
set_option maxRecDepth 15000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender


theorem singleReply (w l i r v a xs z) (ok : byOffer w l i r v a xs=some z)
    (lack : z.literal=.needEvidence) :
    z.net=.independent ↔ CanUse i a w ∧
      ∃ o, i.offer=some o ∧ o.request.offered.what.giver=i.file.payment.i.surety ∧
        liveAt i.file i.facts.starts o.request.offered.time=true ∧
        Inheritance.Conditions i.file i.data o.request.offered.time ∧
        0<Inheritance.cap i.file ∧
        ∃ d : Refusal.Denial, occurred a i.facts.changed o.request.offered.time d.when_=false ∧
          ∀ price, Proper i v a i.file.payment.move.date z.whole.account.outstanding price o d := by
  rw [onMissing _ _ _ _ _ _ _ _ ok lack]
  apply and_congr_right
  intro _
  constructor
  · intro all
    obtain ⟨o,x,k,e,c,p,d,m,pos,b,g,act⟩ := (enough_iff ..).mp (all 0)
    have no : occurred a i.facts.changed o.request.offered.time d.when_=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp [required,h] at pos
    refine ⟨o,x,k,e,c,p,d,no,?_⟩
    intro price
    have same : required i a z.whole.account.outstanding price o d =
        required i a z.whole.account.outstanding 0 o d := by simp [required,no]
    simp only [Proper,same]
    exact ⟨m,pos,b,g,act⟩
  rintro ⟨o,x,k,e,c,p,d,_,h⟩ price
  exact (enough_iff ..).mpr ⟨o,x,k,e,c,p,d,h price⟩

end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
