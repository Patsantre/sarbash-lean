import Dogma.ActualPosting
import Dogma.ExactProportion



set_option autoImplicit false
namespace Dogma.Destination.Quota

theorem reconstruction {n d : Nat} {es : List Entry} {xs : List Share}
    (h : scale d xs=top n es) : Proportional n d es xs := by
  induction es generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons a as => contradiction
  | cons e es ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rcases x with ⟨g,u⟩
      simp only [scale,top,List.map_cons,List.cons.injEq,Row.mk.injEq] at h
      obtain ⟨⟨rfl,num⟩,tail⟩ := h
      exact .cons num (ih tail)

theorem recordable {p s z xs} (h : plan p s=some z) (k : scale z.denominator xs=z.rows) :
    settle p s=.recorded z.reason xs z.surplus := by
  obtain ⟨ys,route,pos,den,rows,extra⟩ := (plan_iff ..).mp h
  rw [rows,den] at k
  have a := reconstruction k
  rw [den] at pos
  refine (settle_iff ..).mpr ⟨ys,route,⟨pos,Nat.min_le_right ..,a⟩,?_⟩
  rw [extra,den,Nat.eq_of_mul_eq_mul_right pos a.volume]
  omega

theorem integer_iff (p s c xs k) :
    settle p s=.recorded c xs k ↔
    ∃ z, plan p s=some z ∧ z.reason=c ∧ z.surplus=k ∧ scale z.denominator xs=z.rows := by
  refine ⟨recorded,?_⟩
  rintro ⟨z,h,rfl,rfl,w⟩
  exact recordable h w

theorem designated (p : Payment) (es : List Entry) (x : Entry)
    (h : enoughToAsk p es=true) (a : x ∈ es) :
    start {view:=quotation} p es (.only (document p x)) usual =
    .recorded .appointed [⟨x,min p.units x.bond.units⟩] (p.units-x.bond.units) := by
  unfold start
  rw [canName {view:=quotation} p es x rfl h a]
  exact Early.Post.single p x ((((applies_iff ..).mp h).1.2.2.2 x a).2.1)

end Dogma.Destination.Quota
