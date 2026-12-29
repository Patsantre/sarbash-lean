import Dogma.MixedWeather
set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Weather

def claim (v r) (x : Case) (n t ys) :=
  if route x && damage x && (Money.visible t ys).all (fun y => y.uid != x.shipment.uid)
    then Opportunity.collect v r (matter x) n t ys else []

theorem relief (v r x n t ys e q z) : (e,q,z)∈claim v r x n t ys ↔
    Wrong x ∧ damage x=true ∧ (∀ y∈Money.visible t ys,y.uid≠x.shipment.uid) ∧
    Opportunity.Feasible v r (matter x) e.omission n ∧
    e.breach=false ∧ e.growth=false ∧ q=⟨.neither,false,Opportunity.choice v (matter x) e.omission⟩ ∧
    Money.Admissible (Opportunity.dossier (matter x)) t ys ∧
    let paid := volume (Money.debt (Opportunity.dossier (matter x))) t ys
    z=⟨n,(loss x).units-n-paid,paid-((loss x).units-n)⟩ := by
  have l (s : Bool) (a : List (Episodes × Powers × Figures)) :
      (e,q,z)∈(if s then a else []) ↔ s=true ∧ (e,q,z)∈a := by cases s <;> simp
  simp only [claim,l,Bool.and_eq_true,place,List.all_eq_true,bne_iff_ne,
    Opportunity.money,Opportunity.court,and_assoc]
  rfl

theorem power (v x k) (g : damage x=true) : Opportunity.choice v (matter x) k=true ↔
    room x=true ∧ x.reasonable=true ∧ (v.omitted=.objective ∨ k=true) := by
  simp only [damage,Bool.and_eq_true,decide_eq_true_eq] at g
  have price : 0<x.price := g.1.1.1.2.2.2
  cases h : room x
  · simp [Opportunity.opened,matter,h]
  obtain ⟨_,_,a⟩ := (usable ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,i,_⟩ := a
  have m := Nat.mul_pos price i
  simp [Opportunity.opened,matter,h,m]

theorem reduce (v x n t ys e q z) (h : (e,q,z)∈claim v .limited x n t ys) (i : 0<n) :
    x.actual ∉ Venue.answers .quote .all false x.venue ∧
    (∃ w,x.notice=some w ∧ Available x w) ∧ n≤x.price*x.plan.protects ∧
    x.reasonable=true ∧ (v.omitted=.objective ∨ e.omission=true) := by
  obtain ⟨d,b,_,⟨_,_,_,_,a,c⟩,_⟩ := (relief ..).mp h
  have g := (power _ _ _ b).mp (a.resolve_left (by omega))
  have w := c rfl
  simp [matter,g.1] at w
  exact ⟨differs _ d,(usable ..).mp g.1,w,g.2⟩
end Dogma.Redress.Shared.Division.Weather
