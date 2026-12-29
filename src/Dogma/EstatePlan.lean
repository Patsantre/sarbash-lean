import Dogma.EstatePurse
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Inheritance.File
open Collateral Mortal.Pool



def report (b : Case) (e : Data) (v : Rank.FreeRule) :=
  (inspect b e).map fun y => (y,plans v (balance b e))

theorem reported (b e v y xs) : report b e v=some (y,xs) ↔
    inspect b e=some y ∧ xs=plans v (balance b e) := by
  cases h : inspect b e <;> simp [report,h,eq_comm]

theorem shared (b e v y xs) (h : report b e v=some (y,xs)) (x) (p : x ∈ xs) :
    x.old + (x.fresh-amount b e)+amount b e+e.accepted.consumed≤e.accepted.value ∧
    x.old≤b.payment.primary.b.units-b.payment.paid.attributed ∧
    amount b e≤x.fresh ∧ x.fresh≤b.payment.paid.attributed := by
  obtain ⟨ok,rfl⟩ := (reported ..).mp h
  obtain ⟨_,k,_⟩ := (inspect_iff ..).mp ok
  have m := ((ready_iff ..).mp k).2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g,a,u⟩ := noMore _ _ _ p
  have r := ((possiblePlan ..).mp p).2
  change amount b e + e.accepted.consumed≤e.accepted.value at m
  simp only [balance] at g a u r
  omega
end Dogma.Personal.Transfer.Inheritance.File
