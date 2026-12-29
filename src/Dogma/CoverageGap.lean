import Dogma.CoverageLimit
set_option autoImplicit false
namespace Dogma.Personal.Cash.Limit

def gap (n c x : Nat) := min c (n-x)-(c-x)
theorem size (n c x : Nat) (h : c≤n) :
    gap n c x=min (min c (n-c)) (min x (n-x)) := by
  unfold gap
  omega

theorem attain (n c x d : Nat) (h : c≤n) :
    (∃ u v, Possible n c x u ∧ Possible n c x v ∧ v=u+d) ↔ d≤gap n c x := by
  simp only [endpoints _ _ _ _ h,gap]
  constructor
  · rintro ⟨u,v,_,_,_⟩; omega
  intro p
  exact ⟨c-x,c-x+d,by omega,by omega,rfl⟩

theorem two (n c x : Nat) (h : c≤n) :
    (∃ u v, Possible n c x u ∧ Possible n c x v ∧ u≠v) ↔
      0<c ∧ c<n ∧ 0<x ∧ x<n := by
  simp only [endpoints _ _ _ _ h]
  constructor
  · rintro ⟨u,v,_,_,_⟩; omega
  rintro ⟨_,_,_,_⟩
  exact ⟨c-x,min c (n-x),by omega,by omega,by omega⟩

theorem examples :
    gap 100 15 45=15 ∧ gap 100 88 48=12 ∧
    gap 100 48 4=4 ∧ gap 100 48 95=5 ∧
    gap 100 50 50=50 ∧ gap 100 0 9=0 ∧ gap 100 100 9=0 ∧
    gap 100 50 0=0 ∧ gap 100 50 101=0 := by decide
end Dogma.Personal.Cash.Limit
