import Dogma.PledgeAddressed
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender

theorem noTable (w l i) (h : ¬ Attached i w) : basis w l i=none := by
  cases g : basis w l i with
  | none => rfl
  | some r =>
    obtain ⟨_,a,k⟩ := (priced ..).mp g
    exact False.elim (h (fromPrice w l i (fun eq => k (a.symm.trans eq))))

theorem outside (w l i r v a xs z)
    (ok : byOffer w l i r v a xs=some z)
    (dated : a≠.face) (h : ¬ Attached i w) :
    z.net=.paid ∨ (∃ e, z.net=.whole e) ∨ z.net=.noRequest ∨ z.net=.needEvidence := by
  obtain ⟨e,_,n⟩ := (docket_iff ..).mp ok
  rw [n,← ((verified ..).mp e).2]
  have stop : ∀ b k, next w l i xs b k=.needEvidence := by
    intro b k; simp [next,noTable w l i h]
  unfold applyTo
  cases a' : z.whole.why <;> cases q : z.whole.beforeRefusal <;>
    by_cases u : z.whole.account.outstanding=0 <;>
      simp [a',q,u,stop,decideOn,CanUse,dated,h]

end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
