import Dogma.PledgeDocuments
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Endorsement

theorem original (b g v n d r k l)
    (ok : (r,Answer.amount k l) ∈ review b g v n (some d))
    (proper : d.category=.endorsement ∧ d.key=g.lien.id) (view : Papers.Reading) :
    ∃ z, titleOf b=some z ∧ k+l=r.interest.fresh ∧
      Papers.deliver b.reading view b.payment b.claim b.paid b.clauses b.cut .endorsement d=
        some (z.successor.units,l+(z.successor.units-r.interest.fresh)) ∧
      (l+(z.successor.units-r.interest.fresh)=l ↔ r.interest.fresh=z.successor.units) := by
  obtain ⟨z,t,rule,_,cov,_,a⟩ := (review_iff ..).mp ok
  have small := cov.2.2.2.1
  have e := balance _ _ _ _ _ _ a
  have same := cov.1
  rw [←proper.2] at same
  refine ⟨z,t,e,?_,by omega⟩
  have u : d.quantity≤r.interest.fresh ∧ Papers.amount z b.payment.i .endorsement b.cut d=k := by
    simp only [check,proper.1,same,true_and] at a
    split at a
    · cases a
    · cases a;exact ⟨by omega,rfl⟩
  obtain ⟨h,w,law,m⟩ := (Papers.convey_iff ..).mp t
  rw [Papers.deliver_iff]
  refine ⟨h,w,true,rule,(Papers.respond_iff ..).mpr ⟨z,(title ..).mpr ⟨law,m⟩,
    by omega,fun _ => same,rfl,?_⟩⟩
  simp only [Papers.outstanding,Papers.wanted,Papers.applicable,same,u.2]
  simp
  omega

theorem agrees (b g v n d r k l)
    (ok : (r,Answer.amount k l) ∈ review b g v n (some d))
    (proper : d.category=.endorsement ∧ d.key=g.lien.id)
    (whole : g.maximum=b.payment.primary.b.units) (view : Papers.Reading) :
    Papers.deliver b.reading view b.payment b.claim b.paid b.clauses b.cut .endorsement d=
      some (b.payment.paid.attributed,l) := by
  obtain ⟨z,t,_,h,c⟩ := original _ _ _ _ _ _ _ _ ok proper view
  obtain ⟨y,s,_,_,cov,_⟩ := (review_iff ..).mp ok
  rw [t] at s
  cases s
  have p := (title ..).mpr ((Papers.convey_iff ..).mp t).2.2
  obtain ⟨_,_,_,_,_,_,a,e,_⟩ := extent _ _ _ p
  have j := fullCover z g r.interest ((extent_iff ..).mpr cov) (whole.trans e.symm)
  rw [h,c.mpr j.2.1,a]

theorem excess (b z r d) : check b z r (some d)=.discrepancy ↔
    d.category=.endorsement ∧ z.terms.security=some d.key ∧ r.interest.fresh<d.quantity := by
  simp only [check]
  split <;> rename_i h <;> simp [h]
end Dogma.Personal.Transfer.Collateral.Endorsement
