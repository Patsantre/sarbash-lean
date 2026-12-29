import Dogma.OwnDeliveryTender

set_option autoImplicit false
namespace Dogma.Cession.OwnDelivery.Tender
open Mail Redress

theorem liability (f t d v z) :
    ((decideCase f t d v).reviewOfConduct.bind Answer.damages)=some z ↔
    Matched f t ∧ ∃ s, OnRecord f t d s ∧ Burden f t d s ∧
      ∃ x, v=some x ∧ Assessed f t s x z := by
  cases h : ready f t <;> simp [decideCase,h,←ready_iff,evaluate,award_iff]

theorem proposal {f t d v z} (ok : ((decideCase f t d v).reviewOfConduct.bind Answer.damages)=some z)
    (e m) (event : f.event.response=.refusal e m) :
    Separate f t e ∧ m=true ∧ e.received=false ∧
      ∃ s u, review f.initial f.box e.act.time f.trail=some s ∧ snapshot f=some u ∧
        s.current=u.current ∧ s.history=u.history ∧ s.history.getLast?=some f.act.move ∧
        Quality.Exact .alternative ⟨s.current.b,f.act.whenDue,f.places⟩ e ∧
        e.act.what.units=s.current.b.units ∧ e.act.what.recipient=f.act.move.next ∧
        e.act.what.giver=f.act.move.debtor ∧
        s.current.b.units+s.toHolder+s.toOthers=f.initial.b.units := by
  obtain ⟨h,a,r,_⟩ := (liability ..).mp ok
  obtain ⟨_,_,j,s,u,p,q,same,past⟩ := h e m event
  obtain ⟨snap,who,_,_,_,_,_,_,_,_,time,_,_,_,_,vi,_⟩ := r.1
  have eq : u=a := Option.some.inj (q.symm.trans snap)
  subst u
  obtain ⟨_,deb,cre,_⟩ := who.2.2.1
  have good := vi.2
  rw [DefaultTime.Breach,event] at good
  rcases good with ⟨o,ident,miss,quality⟩|⟨w,ident,_⟩
  · obtain ⟨rfl,g⟩ := DefaultTime.Conduct.refusal.inj ident
    have sameB : DefaultTime.subject (scene f a) f.event=a.current.b := by
      simp [DefaultTime.subject,event,DefaultTime.remaining,scene,volume]
    rw [sameB,time,←same] at quality
    obtain ⟨_,_,⟨snd,rcv,_⟩,_⟩ := quality.1
    refine ⟨j,g,miss,s,a,p,snap,same,past,(congrArg List.getLast? past).trans who.1,quality,quality.2.1,?_,?_,
      (no_duplicate _ _ _ _ _ p).1⟩
    · rw [←same] at cre
      exact rcv.symm.trans cre.symm
    · rw [←same] at deb
      exact snd.symm.trans deb.symm

theorem disjoint {f t d v a} (h : (decideCase f t d v).reviewOfConduct=some a)
    (e m) (ev : f.event.response=.refusal e m) (x) (i : x ∈ f.trail)
    (time : x.time.through t=true) : x.uid ≠ e.act.uid ∧ x.time ≠ e.act.time :=
  ((decision ..).mp h).1 e m ev |>.2.2.1 x i time

theorem omission {f : File} (t d v s n) (h : f.event.response=.omission s n) :
    (decideCase f t d v).reviewOfConduct=some (evaluate f t d v) := by
  simp [decideCase,ready,h]

end Dogma.Cession.OwnDelivery.Tender
