import Dogma.Bilateral
import Dogma.Defects


set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Bilateral.Sides
open Parties

structure Pair where
  left : Side
  right : Side
  deriving DecidableEq, Repr

def separate (xs : List Person) : Bool :=
  match xs with
  | [] => true
  | p::ps => ps.all (· != p) && separate ps

def Once : List Person → Prop
  | [] => True
  | p::ps => (∀ q∈ps, q≠p) ∧ Once ps

theorem fresh (xs : List Person) :
    separate xs=true ↔ Once xs := by
  induction xs with
  | nil => simp [separate,Once]
  | cons x xs ih => simp [separate,ih,Once,List.all_eq_true]

def toward (d : Deal) (a b : Side) (r : Reading) (xs : List Link) :=
  a.ids.any (fun p => b.ids.any (fun q => existsLink d p q r xs))

def Bearing (d : Deal) (a b : Side) (r : Reading) (xs : List Link) : Prop :=
  ∃ p∈a.ids, ∃ q∈b.ids, Direction d p q r xs

theorem bearing (d a b r xs) : toward d a b r xs=true ↔ Bearing d a b r xs := by
  simp [toward,List.any_eq_true,direction_iff,Bearing]

def locates (a b : Side) (x : Link) :=
  a.member x.duty.debtor && b.member x.duty.creditor

def crossing (s : Pair) (d : Deal) (xs : List Link) :=
  xs.all fun x => x.duty.deal != d ||
    ((locates s.left s.right x || locates s.right s.left x) &&
    xs.all fun y => (y.duty.deal != d || y.duty.key != x.duty.key) || y==x)



def valid (s : Pair) (d : Deal) (xs : List Link) :=
  separate (s.left.ids ++ s.right.ids) && crossing s d xs

def Within (s : Pair) (d : Deal) (xs : List Link) : Prop :=
  Once (s.left.ids ++ s.right.ids) ∧
  ∀ x∈xs, x.duty.deal=d →
    ((x.duty.debtor∈s.left.ids ∧ x.duty.creditor∈s.right.ids) ∨
     (x.duty.debtor∈s.right.ids ∧ x.duty.creditor∈s.left.ids)) ∧
    ∀ y∈xs, y.duty.deal=d → y.duty.key=x.duty.key → y=x

theorem within (s d xs) : valid s d xs=true ↔ Within s d xs := by
  simp only [valid,crossing,locates,Bool.and_eq_true,Bool.or_eq_true,member_iff,
    bne_iff_ne,beq_iff_eq,List.all_eq_true,fresh,Within]
  apply and_congr_right
  intro _
  constructor
  · intro k x i h
    obtain ⟨p,q⟩ := (k x i).resolve_left (fun j => j h)
    refine ⟨p,?_⟩
    intro y j e f
    rcases q y j with (l|m)|n
    · exact False.elim (l e)
    · exact False.elim (m f)
    exact n
  intro k x i
  by_cases h : x.duty.deal=d
  · obtain ⟨p,q⟩ := k x i h
    refine .inr ⟨p,?_⟩
    intro y j
    by_cases e : y.duty.deal=d
    · by_cases f : y.duty.key=x.duty.key
      · exact .inr (q y j e f)
      exact .inl (.inr f)
    exact .inl (.inl e)
  exact .inl h

def inspect (s : Pair) (d : Deal) (r : Reading) (xs : List Link) : Option Bool :=
  if valid s d xs then some (toward d s.left s.right r xs && toward d s.right s.left r xs)
  else none

theorem bilateral (s d r xs) :
    inspect s d r xs=some true ↔ Within s d xs ∧
      Bearing d s.left s.right r xs ∧ Bearing d s.right s.left r xs := by
  simp [inspect,Defects.if_result,within,bearing]

theorem missingDirection (s d r xs) :
    inspect s d r xs=some false ↔ Within s d xs ∧
      ¬(Bearing d s.left s.right r xs ∧ Bearing d s.right s.left r xs) := by
  rw [inspect,Defects.if_result,within,Option.some.injEq]
  apply and_congr_right
  intro _
  rw [←bearing,←bearing]
  cases toward d s.left s.right r xs <;> cases toward d s.right s.left r xs <;> decide

def pair (p q : Person) : Pair := ⟨⟨p,[]⟩,⟨q,[]⟩⟩

theorem original (p q d r xs) (h : Within (pair p q) d xs) :
    inspect (pair p q) d r xs=some (twoSided d p q r xs) := by
  have t := (within ..).mpr h
  have k : p≠q := by
    have v := h.1
    intro e
    exact v.1 q (by simp [pair,Side.ids]) e.symm
  rw [inspect,if_pos t]
  have u : (p != q)=true := (bne_iff_ne _ _).mpr k
  simp [toward,pair,Side.ids,twoSided,u]

end Dogma.Bilateral.Sides
