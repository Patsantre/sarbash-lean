import Dogma.CoveragePayment
set_option autoImplicit false
namespace Dogma.Personal.Cash.Limit
open Obligations.Surety



def Possible (n c x k : Nat) :=
  ∃ f s, f≤n-c ∧ s≤c ∧ f+s=min x n ∧ k+s=c

theorem endpoints (n c x k : Nat) (h : c≤n) :
    Possible n c x k ↔ c-x≤k ∧ k≤min c (n-x) := by
  constructor
  · rintro ⟨f,s,hf,hs,eq,e⟩; omega
  · intro bounds
    exact ⟨min x n-(c-k),c-k,by omega,by omega,by omega,by omega⟩

theorem remaining (n c x k : Nat) (h : c≤n) :
    Keep n c x k ↔ k=min c (n-x) := by
  rw [←Cash.exact _ _ _ _ h,(payment ..).1]
  dsimp only
  omega

theorem before (n c x : Nat) (h : c≤n) (p : 0<c) :
    Keep n c x c ↔ x≤n-c := by rw [remaining _ _ _ _ h]; omega

theorem maximum (n c x k : Nat) (h : c≤n) :
    Keep n c x k ↔ Possible n c x k ∧ ∀ y, Possible n c x y → y≤k := by
  rw [remaining _ _ _ _ h]
  simp only [endpoints _ _ _ _ h]
  constructor
  · intro eq; exact ⟨by omega,fun _ _ => by omega⟩
  · rintro ⟨g,z⟩
    have upper := z (min c (n-x)) (by omega)
    omega

theorem minimum (n c x : Nat) (h : c≤n) :
    let k := (PrincipalParts.apply ⟨c,n-c⟩ x .securedFirstByAgreement).remaining.secured
    k=c-x ∧ Possible n c x k ∧ ∀ y, Possible n c x y → k≤y := by
  simp only [PrincipalParts.apply,endpoints _ _ _ _ h]
  exact ⟨by omega,by omega,fun _ _ => by omega⟩

theorem strict (n c x : Nat) (h : 0<c) (j : c<n) (a : 0<x) (b : x<n) :
    c-x<min c (n-x) := by omega

theorem several (n c : Nat) (h : c≤n) (xs : List Nat) (k : Nat) :
    (series ⟨c,n-c⟩ xs).secured=k ↔ k=min c (n-xs.foldr (fun a b => a+b) 0) := by
  rw [cumulative,Cash.exact _ _ _ _ h,remaining _ _ _ _ h]

theorem limits :
    ([49,50,51,70,99,100,101].map (fun x => (left ⟨50,50⟩ x).secured))=[50,50,49,30,1,0,0] ∧
    series ⟨50,50⟩ [49,1,20]=⟨30,0⟩ ∧ Keep 100 0 101 0 ∧ ¬101≤100-0 := by
  exact ⟨rfl,rfl,(remaining _ _ _ _ (by decide)).mpr rfl,by decide⟩
end Dogma.Personal.Cash.Limit
