import Dogma.SecondaryMeans
set_option autoImplicit false
namespace Dogma.Secondary.Means




def Course (o d p q x y : Nat) :=
  d ≤ o ∧ ∃ first second, first ≤ p ∧ second ≤ q ∧
     x+first = d ∧ y+second = x ∧ (p-first)+(q-second) ≤ o-d

def path (o d p q x y : Nat) :=
  decide (d ≤ o ∧ x ≤ d ∧ d ≤ x+p ∧ y ≤ x ∧ x ≤ y+q ∧ y+p+q ≤ o)

theorem path_iff (o d p q x y : Nat) :
    path o d p q x y = true ↔ Course o d p q x y := by
  simp only [path,decide_eq_true_eq,Course]
  constructor
  · intro h; exact ⟨h.1,d-x,x-y,by omega,by omega,by omega,by omega,by omega⟩
  · rintro ⟨_,_,_,_,_,_,_,_⟩;omega

theorem same (o d p q x y : Nat) (h : Course o d p q x y) :
    x+p ≤ o ∧ y+p+q ≤ o ∧ y ≤ x ∧ x-y ≤ q ∧ x ≤ d ∧ d-x ≤ p := by
  rw [←path_iff] at h
  simp [path] at h;omega

theorem live (o d p q : Nat) (f : d ≤ o) (k : p+q ≤ o) :
    Course o d p q (d-p) (d-p-q) ∧
    Course o d p q (min d (o-p)) (min d (o-p-q)) := by
  simp [← path_iff,path];omega

def pair (v : Reading) (id o d p q x y bound : Nat) (t t' : Moment)
    (before after : Option Snapshot) : Option (Assessment × Assessment) :=
  if t.earlier t' && path o d p q x y then do
    let a ← review v id o p x bound t before
    let b ← review v id o (p+q) y bound t' after
    some (a,b)
  else none

theorem pair_iff (v : Reading) (id o d p q x y bound : Nat) (t t' : Moment)
    (before after : Option Snapshot) (a b : Assessment) :
    pair v id o d p q x y bound t t' before after = some (a,b) ↔
      t.earlier t' = true ∧ Course o d p q x y ∧
        review v id o p x bound t before = some a ∧
        review v id o (p+q) y bound t' after = some b := by
  unfold pair
  cases review v id o p x bound t before <;>
    cases review v id o (p+q) y bound t' after <;>
    simp [path_iff,bind,Option.bind,and_assoc]

theorem endpoints_only (x y : Nat) :
    Course 10 6 2 1 x y ↔ 4 ≤ x ∧ x ≤ 6 ∧ y ≤ x ∧ x ≤ y+1 := by
  simp [←path_iff,path];omega

theorem every_amount (due a b n : Nat) :
    (∃ k, admissible ⟨a,b,k⟩ = true ∧ access .uncovered due (union ⟨a,b,k⟩) = n) ↔
    due-(a+b) ≤ n ∧ n ≤ due-max a b := by
  constructor
  · rintro ⟨k,h,rfl⟩
    have bound := (all_unions a b _).mp ⟨k,h,rfl⟩
    simp only [access];omega
  · intro h
    obtain ⟨k,hk,eq⟩ := (all_unions a b (max (due-n) (max a b))).mpr (by omega)
    exact ⟨k,hk,by simp only [access,eq];omega⟩

namespace Instant


def visibleHistory (h : History) (t : Moment) : History :=
  ⟨h.request,(h.answer.filter (fun q => q.time.through t)).map fun q =>
    {q with what:={q.what with received:=q.what.received.filter (fun u => u.through t)}}⟩

end Instant

def assess (v : Reading) (a : Relation) (due cut : Moment) (h : History)
    (s : Option Snapshot) : Option Assessment := do
  let z ← prelim .citation .receipt a due cut (some h)
  review v h.request.uid a.debt.units 0 z a.bound cut s

theorem assess_iff (v : Reading) (a : Relation) (due cut : Moment) (h : History)
    (s : Option Snapshot) (z : Assessment) :
    assess v a due cut h s = some z ↔
      Established .citation a cut ∧ addressed a due cut h.request = true ∧
      (∀ e, h.answer = some e → valid h.request e = true) ∧
      review v h.request.uid a.debt.units 0 (schedule .receipt h cut) a.bound cut s = some z := by
  simp only [assess,bind,Option.bind_eq_some,prelim_iff];simp [and_assoc]
end Dogma.Secondary.Means
