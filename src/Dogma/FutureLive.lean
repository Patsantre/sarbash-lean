import Dogma.FutureCircles



set_option autoImplicit false
set_option maxHeartbeats 4700000
namespace Dogma.Cession.Prospect.Named.General.Sums

theorem counted (w j x) (ids : Many.Distinct ((pool w j).map pair)) (inside : x∈pool w j) :
    showAs w j x∈catalog w j ↔ w.circle=.original ∨
      volume x.right.b w.date j.cash<x.right.b.units := by
  have z : 0<(basis j x w.date).openAmount ↔
      volume x.right.b w.date j.cash<x.right.b.units := by
    rw [amountAt]
    simp only [balance,settle]
    omega
  rw [competitors,←z]
  constructor
  · rintro ⟨y,h,s,e⟩
    have p : pair y=pair x := by simpa only [coordinates] using congrArg pair e
    cases byPair ids h inside p
    exact s
  exact fun h => ⟨x,inside,h,rfl⟩

theorem members (w j x t s) (h : Found w j x t s) :
    (showAs w j x∈catalog w j ∧ showAs w (earlierCash w j) x∈catalog w (earlierCash w j)) ∧
    (w.circle=.live →
      volume x.right.b w.date j.cash<x.right.b.units ∧
      volume x.right.b w.date (earlierCash w j).cash<x.right.b.units) := by
  obtain ⟨_,_,_,_,_,k,p,_,⟨_,b⟩,a⟩ := h
  have q := among _ _ _ _ a.2.2.1
  have l := among _ _ _ _ b.2.2.1
  refine ⟨⟨q,l⟩,fun live => ?_⟩
  have n : w.circle≠.original := by simp [live]
  exact ⟨((counted _ _ _ p k).mp q).resolve_left n,
    ((counted w (earlierCash w j) x p k).mp l).resolve_left n⟩

theorem exhausted (w j x t s) (h : Found w j x t s) (i : w.circle=.live)
    (y) (m : y∈pool w j) (u : y.right.b.units≤volume y.right.b w.date j.cash) :
    showAs w j y∉catalog w j ∧
      ∀ p∈wires j y w.date,p.uid≠w.terms.id ∧ y.born.earlier p.time=true ∧ Qualifies y.right.b p := by
  have ids := h.2.2.2.2.2.2.1
  exact ⟨fun q => (counted _ _ _ ids m).mp q |>.elim (by simp [i]) (fun a => (Nat.not_lt.mpr u) a),
    payment _ _ _ _ _ h _ m⟩

theorem uniqueRight (w j x t s) (h : Found w j x t s) (mode : w.choice=.one)
    (y) (m : y∈pool w j) (u : volume y.right.b w.date j.cash<y.right.b.units)
    (fits : Within w.wording (showAs w j y)) : x=y := by
  obtain ⟨_,_,_,_,_,k,p,_,_,a⟩ := h
  rw [mode] at a
  have e := (oneName a).2.2 _ ((counted _ _ _ p m).mpr (.inr u)) fits
  apply byPair p k m
  simpa only [coordinates] using congrArg pair e

end Dogma.Cession.Prospect.Named.General.Sums
