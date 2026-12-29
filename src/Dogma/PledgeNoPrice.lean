import Dogma.PledgeTenderReport
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender

theorem zeroTest (i v a t n) :
    enough i v a t n 0=true ↔ ∀ p, enough i v a t n p=true := by
  constructor
  · intro k p
    obtain ⟨o,x,r,l,f,u,d,m,pos,b,g,ok⟩ := (enough_iff ..).mp k
    have no : occurred a i.facts.changed o.request.offered.time d.when_=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp [required,h] at pos
    have eq : required i a n 0 o d=required i a n p o d := by simp [required,no]
    rw [eq] at pos b g ok
    exact (enough_iff ..).mpr ⟨o,x,r,l,f,u,d,m,pos,b,g,ok⟩
  intro h
  exact h 0

theorem despiteGap (w l i r v a xs z) (ok : byOffer w l i r v a xs=some z)
    (lack : z.literal=.needEvidence) (attached : CanUse i a w) :
    (z.net=.independent ↔ ∀ p, enough i v a i.file.payment.move.date z.whole.account.outstanding p=true) ∧
    (z.net=.needEvidence ↔ ∃ p, enough i v a i.file.payment.move.date z.whole.account.outstanding p=false) := by
  rw [((docket_iff ..).mp ok).2.2,lack,←zeroTest]
  by_cases h : enough i v a i.file.payment.move.date z.whole.account.outstanding 0=true
  · have all := (zeroTest ..).mp h
    simp [decideOn,attached,h,all]
  have x : ∃ p, enough i v a i.file.payment.move.date z.whole.account.outstanding p=false :=
    ⟨0,Bool.eq_false_iff.mpr h⟩
  simp [decideOn,attached,x,h]

theorem onMissing (w l i r v a xs z) (ok : byOffer w l i r v a xs=some z)
    (lack : z.literal=.needEvidence) :
    z.net=.independent ↔ CanUse i a w ∧
      ∀ p, enough i v a i.file.payment.move.date z.whole.account.outstanding p=true := by
  rw [((docket_iff ..).mp ok).2.2,lack,←zeroTest]
  simp only [decideOn]; split <;> simp_all

theorem foreignEvent (w l i r v a xs z) (ok : byOffer w l i r v a xs=some z)
    (lack : z.literal=.needEvidence) (dated : a ≠ .face) (wrong : ¬ Attached i w) :
    z.net=.needEvidence := by
  rw [((docket_iff ..).mp ok).2.2,lack]
  simp [decideOn,CanUse,dated,wrong]

theorem notTooMuch (i v a t n p o) (here : i.offer=some o)
    (excess : n≤o.request.offered.what.units ∨
      p<o.request.offered.what.units ∧
      ∀ d, Identified i v o d t → occurred a i.facts.changed o.request.offered.time d.when_=true) :
    enough i v a t n p=false := by
  apply Bool.eq_false_iff.mpr
  intro q
  obtain ⟨y,d,e,w,_,eq,_,_,lt⟩ := observed _ _ _ _ _ _ q
  have same := Option.some.inj (here.symm.trans e)
  subst y
  rcases excess with g|⟨g,b⟩
  · omega
  simp [required,b d w] at eq
  omega

end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
