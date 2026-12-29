import Dogma.GuaranteeProperty


set_option autoImplicit false
namespace Dogma.Guarantee.Personal.Cash
def measured (x : Docket) (xs : List Lot) (c : Key) (unitOf : Key → Key) :=
  x.text.text.object==.money c &&
    (general x.text.text.parties.guarantor xs).all (fun k => unitOf k.key==c)
def missing (x n xs c unitOf) :=
  if measured x xs c unitOf then gap x n xs else none
theorem figure (x n xs c u k) :
    missing x n xs c u=some k ↔
      x.text.text.object=.money c ∧
      (∀ z ∈ general x.text.text.parties.guarantor xs, u z.key=c) ∧ gap x n xs=some k := by
  unfold missing
  split
  · next h => simp [measured,List.all_eq_true] at h; simp [h]; exact fun _ => h.2
  · next h =>
    simp [measured,List.all_eq_true] at h
    simp
    intro a b
    obtain ⟨z,m,j⟩ := h a
    exact (j (b z m)).elim

theorem enough (x n xs c u) :
    missing x n xs c u=some 0 ↔
      x.text.text.object=.money c ∧
      (∀ z ∈ general x.text.text.parties.guarantor xs, u z.key=c) ∧
      ∃ a b,pools x n xs=some (a,b) ∧ n≤funds b := by
  rw [figure,ready]

open Issuance.Sole.Example
def change (a : Asset) : Docket := {sample with text:={dispatch with text:={bank400 with object:=a}}}
def cash := [{held with availableMoney:=700}]
def one : Key → Key := fun _ => 1
theorem units :
    gap (change (.bonds 1)) 400 cash=some 0 ∧
    missing (change (.bonds 1)) 400 cash 1 one=none ∧
    missing (change (.money 2)) 400 cash 1 one=none ∧
    missing (change (.money 2)) 400 cash 2 one=none ∧
    missing sample 400 cash 1 one=some 0 ∧
    missing sample 400 [held] 1 one=some 10 ∧
    missing sample 400 [held,nextOne] 1 (fun k => if k=3 then 2 else 1)=none ∧
    missing sample 400 [home,held] 1 (fun k => if k=1 then 2 else 1)=some 10 := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Personal.Cash
