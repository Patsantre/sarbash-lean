import Dogma.PledgeTenderFace
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender



def Attached (i : Input) (w : From := .start) :=
  let x := i.facts
  let g := i.old.lien
  x.b=i.file.payment.primary.b ∧ x.p=i.file.payment.i.surety ∧
  x.signed=i.data.signed ∧ x.starts.day=i.file.payment.i.effectiveFrom ∧
  g=i.now.lien ∧ x.owner=g.provider ∧ x.grantor=g.provider ∧
  x.pledge=g.id ∧ x.affectedPledge=g.id ∧
  x.securedDebt=g.secured ∧ x.b.key=g.secured ∧
  x.signed.through x.starts=true ∧ x.starts.earlier x.changed=true ∧
  x.changed.earlier i.file.payment.move.date=true ∧ x.changed.through i.file.cut=true ∧
  i.file.payment.primary.terms.security=some g.id ∧
  other i.file i.old=true ∧ x.since.through (since w x)=true ∧
  Loss i.old i.now x ∧ liveAt i.file x.starts x.starts=true ∧ liveAt i.file x.starts x.changed=true
instance (i : Input) (w : From) : Decidable (Attached i w) := by unfold Attached;dsimp only;infer_instance

def CanUse (i : Input) (a : On) (w : From := .start) := a=.face ∨ Attached i w
instance (i a w) : Decidable (CanUse i a w) := by unfold CanUse;infer_instance

theorem sameSubject (w : From) (i : Input) (h : Same w i.file i.data i.old i.facts)
    (k : Loss i.old i.now i.facts)
    (sec : i.file.payment.primary.terms.security=some i.old.lien.id) : Attached i w := by
  have distinct := (together _ _ _ _ _ h).1
  obtain ⟨b,p,s,start,atStart,before,cut,g,l,d,r,first,last⟩ := h
  obtain ⟨_,u,y,m,_,_,signed,_,later,_⟩ := (Lost.ties ..).mp r
  exact ⟨b,p,s,start,k.2.1,u.trans g,g,l,y.symm.trans l,d,m.trans d,signed,later,before,cut,
    sec,distinct,atStart,k,first,last⟩

theorem fromPrice (w l i) (plan : readings w l (underlying i)≠[]) : Attached i w := by
  obtain ⟨a,b,mem⟩ : ∃ a b, (a,b) ∈ readings w l (underlying i) := by
    cases h : readings w l (underlying i) with
    | nil => contradiction
    | cons x _ => exact ⟨x.1,x.2,List.mem_cons_self ..⟩
  obtain ⟨⟨z,⟨_,h,k⟩,e,_,_,_,cov,_⟩,_⟩ :=
    (compare_iff ..).mp (((readings_iff ..).mp mem).1)
  have eq := ((Papers.convey_iff ..).mp e).2.2.2
  have secured := cov.1
  rw [←eq] at secured
  exact sameSubject w i h k secured

theorem identity (w i) (h : Attached i w) :
    i.file.payment.primary.terms.security=some i.facts.affectedPledge ∧
    i.facts.grantor≠i.file.payment.i.surety ∧
    i.facts.grantor≠i.file.payment.primary.b.creditor ∧
    i.facts.since.through (since w i.facts)=true ∧
    i.facts.since.through i.facts.starts=true ∧
    i.facts.since.earlier i.facts.changed=true := by
  obtain ⟨_,_,_,_,_,_,g,_,e,_,_,signed,after,_,_,s,u,t,_⟩ := h
  rw [g,e]
  have d := (other_iff ..).mp u
  refine ⟨s,d.1,d.2,t,?_⟩
  cases w <;> simp only [since,Moment.through_iff,Moment.before_iff] at signed after t ⊢ <;> omega

theorem dateSource (w : From) (i : Input) (a : On) (dated : a ≠ .face) (h : CanUse i a w) :
    i.facts.b=i.file.payment.primary.b ∧ i.facts.p=i.file.payment.i.surety ∧
    i.facts.securedDebt=i.file.payment.primary.b.key ∧
    i.facts.affectedPledge=i.old.lien.id ∧ i.facts.owner=i.now.lien.provider ∧
    i.facts.starts.earlier i.facts.changed=true ∧ i.facts.changed.earlier i.file.payment.move.date=true := by
  obtain ⟨b,p,_,_,eq,o,_,_,l,d,k,_,s,t,_⟩ := h.resolve_left dated
  exact ⟨b,p,by rw [←b,k,d],l,by rw [←eq,o],s,t⟩

theorem requireDate (w : From) (i : Input) (a : On) (v t n)
    (dated : a ≠ .face) (wrong : ¬ Attached i w) :
    ¬ (CanUse i a w ∧ enough i v a t n 0=true) :=
  fun h => wrong (h.1.resolve_left dated)

end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
