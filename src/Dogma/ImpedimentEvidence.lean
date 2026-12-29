import Dogma.ImpedimentLoadingTests


set_option autoImplicit false
namespace Dogma.Impediment.Price.Loading
theorem unanswered (v f) (q : proper f=true) : decision v f=none ↔
    supported f=.conflict ∨ (Imputed v f.event f.act ∧ supported f=.unknown) := by
  rw [←agency]
  cases h : charge v f.event f.act <;> cases w : supported f <;>
    simp [decision,finding,q,h,w]
theorem independent (v f) (q : proper f=true) (k : ¬Imputed v f.event f.act)
    (n : supported f≠.conflict) : decision v f=some 0 := by
  rw [←agency] at k
  simp [decision,finding,q,n,k]
namespace Tests
open Impediment.Trials (loader)
def query (a : Bool) (e : Evidence) :=
  {point with act:={loader with atFault:=a},finding:=⟨⟨16,1⟩,e⟩}
theorem distinct :
    check (query true .unknown)=none ∧ check (query false .unknown)=some 0 ∧
    check (query true .conflict)=none ∧ check (query false .conflict)=none ∧
    decision .accepting (query true .unknown)=some 0 ∧
    check (query true .yes)=some 9 ∧ check (query true .no)=some 0 := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Impediment.Price.Loading
