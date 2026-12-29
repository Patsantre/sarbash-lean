import Dogma.AssignmentReview
import Dogma.CessionConsent
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current
open Cession

theorem approved {v c f t cut s a}
    (ok : assess v c f t cut = .ok s) (e : f.price.event.cause = .agreement a) :
    Votes.Permitted (interim f.price) f.price.event.move a.quantity c.votes := by
  rcases ((assess_iff ..).mp ok).2.2.2.1 a e with h|h
  · obtain ⟨_,_,_,_,_,_,_,_,p,_⟩ := (Votes.approval_iff ..).mp h
    exact p
  · exact h.2.2

theorem preserved {v c f t cut s a}
    (ok : assess v c f t cut = .ok s) (e : f.price.event.cause = .agreement a) :
    Votes.title (interim f.price) f.price.event.move t a c.votes .prevent =
      .shifted s ∧ s.atDate = f.price.event.move.date ∧
      s.acquired.b.units = a.quantity ∧
      paid f.price + s.prior.b.units + a.quantity = f.price.initial.b.units := by
  have p := approved ok e
  obtain ⟨_,h,_,_,_,_,_,_,j,u,y,k,_,split⟩ := (assess_iff ..).mp ok
  have q : count (interim f.price) f.price.event.cause = a.quantity := by
    simp only [e,count,Nat.min_eq_right p.2.2.2.2.1]
  have n : s.acquired.b.units = a.quantity := by rw [split.2.1]; exact q
  have z := (conservation _ _ _ ((valid_iff ..).mp ok).2.2.2.2).1
  rw [n] at z
  refine ⟨(Votes.title_iff ..).mpr ⟨?_,Or.inl p,?_⟩,split.2.2.2,n,z⟩
  · obtain ⟨b,_,⟨ps,i,_⟩,pos,le,r⟩ := p
    exact (Votes.object_iff ..).mpr ⟨b,⟨ps,i⟩,pos,le,r⟩
  · have g := ((assess_iff ..).mp ok).2.2.2.2.2.2.2.1
    rw [e] at y k split
    exact ⟨⟨_,rfl,by simp [Moment.through],h⟩,h,g,j,u,y,k,rfl,split⟩

theorem noCutDown {v c f t cut a}
    (e : f.price.event.cause = .agreement a)
    (over : (interim f.price).b.units < a.quantity) :
    ¬∃ s, assess v c f t cut = .ok s := by
  rintro ⟨s,k⟩
  exact Nat.not_lt.mpr (approved k e).2.2.2.2.1 over

theorem dated {v c f t cut s} (ok : assess v c f t cut = .ok s) :
    f.price.event.move.date.through t = true ∧ t.through cut = true ∧
    ∃ d, f.price.event.known = some d ∧
      f.price.event.move.date.through d = true ∧ d.through cut = true := by
  have x := (assess_iff ..).mp ok
  exact ⟨x.2.1,x.1,x.2.2.2.2.2.1⟩

theorem censored {v c f t cut} (ok : t.through cut = true)
    (absent : ∀ k, f.price.event.known = some k → k.through cut = false) :
    assess v c f t cut = .error .notConfirmed := by
  have z : certain f.price.event cut = false := by
    cases g : f.price.event.known with
    | none => simp [certain,g,Option.any]
    | some k => simp [certain,g,Option.any,absent k g]
  simp [assess,ok,z]

end Dogma.Offset.Triangle.ByAssignment.Current
