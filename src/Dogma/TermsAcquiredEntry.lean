import Dogma.TermsAcquiredGoods



set_option autoImplicit false
namespace Dogma.Cession.TermsAcquired.Quantity
open TermsAt Mail
variable {α : Type} [DecidableEq α]

def entry (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α)) :=
  (choose f xs r i).map fun (v,a) =>
    (v,a.prior.current.b.creditor,a.date,a.acquired.current,a.terms)

theorem entry_iff (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α))
    (v : Route) (l : Person) (t : Moment) (b : Right) (e : Terms (Roll α)) :
    entry f xs r i = some (v,l,t,b,e) ↔
    Established r v ∧ l=f.move.old ∧ t=f.move.date ∧
    (∃ s, Facts f s ∧ b = {f.initial with b := {f.initial.b with
      creditor:=f.move.next,units:=s.current.b.units}}) ∧
    e.due=f.initial.terms.due ∧ ∃ op, Instruction f xs i v op ∧ Written f op xs e.other := by
  erw [entry,Option.map_eq_some]
  constructor
  · rintro ⟨⟨w,a⟩,q,h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    obtain ⟨k,g⟩ := (choose_iff ..).mp q
    obtain ⟨_,u,_⟩ := carried ((ledger_iff ..).mpr ⟨g.facts,g.shift⟩)
    refine ⟨k,g.facts.same.2.2.2.1,g.point,⟨_,g.facts,?_⟩,g.due,g.rows⟩
    rw [g.shift] at u ⊢
    exact u
  · rintro ⟨k,rfl,rfl,⟨s,g,rfl⟩,u,w⟩
    obtain ⟨_,post,_⟩ := carried ((ledger_iff f s (successor s f.move)).mpr ⟨g,rfl⟩)
    refine ⟨(v,⟨s,successor s f.move,f.move.date,e⟩),
      (choose_iff ..).mpr ⟨k,g,rfl,rfl,u,w⟩,?_⟩
    simp only [Prod.mk.injEq,g.same.2.2.2.1,true_and,and_true]
    exact post

open Tests
theorem sameNumber :
    let view := fun (f : Case) =>
      (entry f rows common none).map fun q => q.2.2.2.1.b.object
    view Goods.empty = some (.thing 13) ∧
    view (Goods.lot (.money 1) []) = some (.money 1) ∧
    view (Goods.lot (.thing 14) []) = some (.thing 14) ∧
    view estate = some (.money 1) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Dogma.Cession.TermsAcquired.Quantity
