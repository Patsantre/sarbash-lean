import Dogma.PledgeRecheck
import Dogma.PledgeDocuments
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Personal.Transfer.Collateral

namespace Endorsement

theorem byShare (b z) (x y : Sale) (a) (h : x.interest=y.interest) :
    check b z x a=check b z y a := by simp only [check,h]


theorem projection (b g v w n m a) :
    (review b g v n a).map (fun x => (x.1.interest,x.2))=
    (review b g w m a).map (fun x => (x.1.interest,x.2)) := by
  cases h : titleOf b with
  | none => simp [review,h]
  | some z =>
    by_cases k : clause b .security=some true ∧ other b g=true
    · simp only [review,h,quotes,if_pos k,List.map_map]
      rfl
    · simp only [review,h,quotes,if_neg k,List.map]
end Endorsement

namespace Damage

theorem inForce (w l i v y) (h : y ∈ compare w l i v) :
    liveAt i.file i.facts.starts i.facts.starts=true ∧
    liveAt i.file i.facts.starts i.facts.changed=true ∧
    i.facts.starts.earlier i.facts.changed=true ∧
    i.facts.changed.earlier i.file.payment.move.date=true ∧
    i.facts.changed.through i.file.cut=true := by
  obtain ⟨⟨_,⟨_,same,_⟩,_⟩,_⟩ := (compare_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,t,u,k⟩ := together _ _ _ _ _ same
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,b⟩ := same
  exact ⟨a,b,t,u,k⟩

theorem invariant (w l i a b) :
    readings w l (earlierAmount i a b)=readings w l i := by
  simp only [readings,independent]

theorem fixed (w l i v) (x y : ResultLine)
    (a : x ∈ compare w l i v) (b : y ∈ compare w l i v)
    (before : x.before.interest=y.before.interest) (after : x.after.interest=y.after.interest) :
    x=y := by
  obtain ⟨⟨z,s⟩,q,r,u,p⟩ := (compare_iff ..).mp a
  obtain ⟨⟨z',t⟩,q',r',u',p'⟩ := (compare_iff ..).mp b
  cases Option.some.inj (s.2.1.symm.trans t.2.1)
  have eq : (x.before,x.after)=(y.before,y.after) := by
    rw [←fixedAmounts _ _ _ _ _ _ s,←fixedAmounts _ _ _ _ _ _ t]
    simp only [redistribute,before,after]
  obtain ⟨sameR,sameS⟩ := Prod.mk.inj eq
  cases x; cases y
  simp_all only

theorem uniqueLeft (w l i a b c)
    (u : (a,b) ∈ readings w l i) (v : (a,c) ∈ readings w l i) : b=c := by
  obtain ⟨_,q,x,y⟩ := (readings_iff ..).mp u
  obtain ⟨_,r,j,k⟩ := (readings_iff ..).mp v
  exact fixed _ _ _ _ _ _ q r (x.symm.trans j) (y.symm.trans k)

theorem uniqueRight (w l i a b c)
    (u : (b,a) ∈ readings w l i) (v : (c,a) ∈ readings w l i) : b=c := by
  obtain ⟨q,_,x,y⟩ := (readings_iff ..).mp u
  obtain ⟨r,_,j,k⟩ := (readings_iff ..).mp v
  exact fixed _ _ _ _ _ _ q r (x.trans j.symm) (y.trans k.symm)

theorem samePapers (w l i a b z u) (h : (a,b) ∈ readings w l i) :
    Endorsement.check i.file z a.before u=Endorsement.check i.file z b.before u ∧
    Endorsement.check i.file z a.after u=Endorsement.check i.file z b.after u := by
  obtain ⟨_,_,x,y⟩ := (readings_iff ..).mp h
  exact ⟨Endorsement.byShare _ _ _ _ _ x,Endorsement.byShare _ _ _ _ _ y⟩
end Damage
end Dogma.Personal.Transfer.Collateral
