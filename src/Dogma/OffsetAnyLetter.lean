import Dogma.OffsetAccess
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Offset.Triangle.ByAssignment
open Cession



theorem replacement (f s n t) (h : Links f s n) (arr : n.what.received=some t)
    (old : Hearing.verdict {} (original f s n) t=.yes) (a q) (pos : 0<q) :
    Hearing.verdict {} (original f s (proposed f t a q)) t=.yes := by
  obtain ⟨_,_,g,k,_,_,r,b,c,_⟩ := h
  have ok := (Hearing.possible {} _ t).mp
    (show (Hearing.verdict {} (original f s n) t).allows true=true by rw [old];rfl)
  obtain ⟨_,_,_,_,id,_,_,_,u,atTime,time,_⟩ := ok
  have p : 0<n.what.amount := id.2.2.2.2.2.2.2.2.2.2
  change n.what.received=some u at atTime
  have eq := Option.some.inj (atTime.symm.trans arr)
  subst u
  change n.time.through t=true at time
  have same : Hearing.threshold {} (original f s (proposed f t a q)) t=
      Hearing.threshold {} (original f s n) t := by
    funext y
    have self : t.through t=true := by simp [Moment.through]
    simp [Hearing.threshold,original,proposed,Hearing.adjusted,Hearing.point,
      identified,address,operative,available,arr,g,k,r,b,c,p,pos,time,self,Option.any]
  unfold Hearing.verdict at old ⊢
  rw [same]; exact old

theorem reshape (v f n t cut s z) (ok : post v f n t cut=some (s,z))
    (id q) (positive : 0<q) :
    ∃ y, post v f (proposed f t id q) t t=some (s,y) := by
  obtain ⟨wire,move,_,⟨h,arr,date,verdict⟩,m,pos,_,l,c,_⟩ := (post_iff ..).mp ok
  have avail := replacement _ _ _ _ h arr verdict id q positive
  have yes : Links f s (proposed f t id q) := by
    obtain ⟨a,b,_,_,j,k,_,_,_,d⟩ := h
    have e : n.time.through t=true := by
      have ok' := (Hearing.possible {} _ t).mp
        (show (Hearing.verdict {} (original f s n) t).allows true=true by rw [verdict];rfl)
      obtain ⟨_,_,_,_,_,_,_,_,u,a',b',_⟩ := ok'
      change n.what.received=some u at a'
      have eq := Option.some.inj (a'.symm.trans arr)
      subst u; exact b'
    refine ⟨a,b,rfl,rfl,j,k,rfl,rfl,rfl,?_⟩
    change f.price.event.move.date.through t=true
    rw [Moment.through_iff] at d e ⊢; omega
  have hq : ∃ y, close (start f s) q=some y := by
    simp only [close]
    split
    · omega
    exact ⟨_,rfl⟩
  obtain ⟨y,j⟩ := hq
  exact ⟨y,(post_iff ..).mpr ⟨wire,move,by simp [Moment.through],⟨yes,rfl,date,avail⟩,
    (consume_iff ..).mp j⟩⟩
end Dogma.Offset.Triangle.ByAssignment
