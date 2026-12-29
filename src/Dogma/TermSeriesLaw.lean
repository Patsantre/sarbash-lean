import Dogma.TermSeries
set_option autoImplicit false
namespace Dogma.Conditions.Relation.TermSeries
open Cluster (Layout Result others)

def Outcome (x : Layout) (a : Term) (w : Watch) (p : Table) (r : Result) :=
  ((¬∃ z, Grounded a w z) ∧ r=⟨none,some x.target,others x a.deal,none⟩) ∨
  ∃ z, Grounded a w z ∧
    r=⟨some z,some {x.target with units:=x.revised},(others x a.deal).map (revise p),none⟩

theorem extend_iff (x a w p r) (h : InScope x a p) :
    (∃ t, Cluster.Rule x a w t ∧ finish p t=r) ↔ Outcome x a w p r := by
  simp [Outcome,Cluster.Rule,h.1,or_and_right,exists_or,and_assoc]
  refine or_congr (and_congr_right' eq_comm) ⟨?_,?_⟩
  · rintro ⟨_,⟨z,g,rfl⟩,rfl⟩
    exact ⟨z,g,rfl⟩
  · rintro ⟨z,g,rfl⟩
    exact ⟨_,⟨z,g,rfl⟩,rfl⟩

theorem run_iff (v x a w p d r) :
    run v x a w p d = some r ↔ Admissible v x a w p d ∧ Outcome x a w p r := by
  unfold run
  split
  · rename_i ok
    have h := (suitable_iff ..).mp ok
    simp [Option.map_eq_some]
    simp only [Admissible, Consent, h, true_and,
      Cluster.confirm_iff, signature_iff, ← extend_iff x a w p r h]
    simp [and_assoc, exists_and_left, show (d.forTable p).complete = d.complete from rfl]
  · rename_i no
    simp [Admissible, mt (suitable_iff ..).mpr no]


theorem fired_iff (v x a w p d r z) :
    (run v x a w p d=some r ∧ r.cause=some z) ↔
      Admissible v x a w p d ∧ Grounded a w z ∧
      r=⟨some z,some {x.target with units:=x.revised},(others x a.deal).map (revise p),none⟩ := by
  rw [run_iff]
  constructor
  · rintro ⟨⟨ok,k⟩,e⟩
    rcases k with ⟨_,rfl⟩|⟨z',g,rfl⟩
    · contradiction
    cases e
    exact ⟨ok,g,rfl⟩
  · rintro ⟨ok,g,rfl⟩
    exact ⟨⟨ok,.inr ⟨z,g,rfl⟩⟩,rfl⟩

theorem pending_iff (v x a w p d r) :
    (run v x a w p d=some r ∧ r.cause=none) ↔
      Admissible v x a w p d ∧ (¬∃ z, Grounded a w z) ∧
      r=⟨none,some x.target,others x a.deal,none⟩ := by
  rw [run_iff]
  constructor
  · rintro ⟨⟨ok,k⟩,e⟩
    rcases k with ⟨b,rfl⟩|⟨_,_,rfl⟩
    · exact ⟨ok,b,rfl⟩
    contradiction
  · rintro ⟨ok,g,rfl⟩
    exact ⟨⟨ok,.inl ⟨g,rfl⟩⟩,rfl⟩

theorem exactTime (v x a w p d r z) (h : run v x a w p d = some r)
    (e : r.cause = some z) :
    Grounded a w z ∧ a.effective.through z.time = true ∧
    z.time.through w.stop = true ∧ z.time.through w.now = true := by
  obtain ⟨ok,g,_⟩ := (fired_iff ..).mp ⟨h,e⟩
  exact ⟨g,moment a w z ok.2.2.2.2 g⟩


theorem sameKeys (v x a w p d r) (h : run v x a w p d=some r) :
    r.localRows.map Bond.key=x.target.key::(others x a.deal).map Bond.key := by
  obtain ⟨_,h⟩ := (run_iff ..).mp h
  rcases h with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;>
    simp [Result.localRows,List.map_map,Function.comp_def,revise]

theorem each (v x a w p d r z) (h : run v x a w p d=some r) (g : r.cause=some z) :
    ∀ y∈p, ∃ b∈others x a.deal, b.key=y.1 ∧ b.units≠y.2 ∧
      {b with units:=y.2}∈r.rest := by
  obtain ⟨ok,_,rfl⟩ := (fired_iff ..).mp ⟨h,g⟩
  rintro ⟨k,n⟩ m
  obtain ⟨_,b,i,q,u,e,t⟩ := ok.1.2.2 _ m
  have i' := (Cluster.other_iff ..).mpr ⟨i,q,u⟩
  change b.key=k at e
  subst k
  exact ⟨b,i',rfl,t,List.mem_map.mpr ⟨b,i',selected _ _ _ ok.1.2.1 m⟩⟩

theorem rest (v x a w p d r) (h : run v x a w p d=some r) (b : Bond)
    (m : b∈others x a.deal) (u : b.key∉p.map Prod.fst) :
    b∈r.rest := by
  rcases ((run_iff ..).mp h).2 with ⟨_,rfl⟩|⟨_,_,rfl⟩
  · exact m
  exact List.mem_map.mpr ⟨b,m,untouched _ _ u⟩

theorem otherDeal (v x a w p d r) (h : run v x a w p d=some r)
    (b : Bond) (ne : b.deal≠a.deal) :
    b ∈ r.book x a.deal ↔ b ∈ x.opening := by
  have no : b∉r.localRows := by
    obtain ⟨a₁,k⟩ := (run_iff ..).mp h
    have target := a₁.2.2.1.2.1
    intro m
    rcases k with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;>
      simp [Result.localRows,Cluster.other_iff,ne] at m
    · exact ne ((congrArg Bond.deal m).trans target)
    rcases m with e|mm
    · exact ne ((congrArg Bond.deal e).trans target)
    · obtain ⟨y,h,e⟩ := mm
      exact ne ((congrArg Bond.deal e.symm).trans h.2.1)
  simp [Result.book,Joint.append,no,Cluster.outside,List.mem_filter,ne]

end Dogma.Conditions.Relation.TermSeries
