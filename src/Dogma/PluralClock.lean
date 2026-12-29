import Dogma.PluralLandmark




set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace Dogma.Plural.External.Clock
open Active

def rank (t : Moment) : List Moment → Nat
  | [] => 0
  | e::es => (if e.through t then 1 else 0) + rank t es

theorem size (t xs) : rank t xs≤xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons e es h => simp only [rank,List.length_cons];split <;> omega

theorem monotone (t u xs) (e : Moment.earlier t u=true) : rank t xs≤rank u xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z zs h =>
    rw [rank,rank]
    split <;> split <;>
      simp only [Moment.through_iff,Moment.before_iff] at * <;> omega

theorem strict (t u xs) (e : Moment.earlier t u=true) (a : u∈xs) :
    rank t xs<rank u xs := by
  induction xs with
  | nil => cases a
  | cons z zs h =>
    rw [rank,rank]
    rcases List.mem_cons.mp a with rfl|a
    · have g := monotone _ _ zs e
      rw [if_pos (show u.through u=true by simp [Moment.through])]
      split <;> simp [Moment.through_iff,Moment.before_iff] at * <;> omega
    · specialize h a
      split <;> split <;> simp only [Moment.through_iff,Moment.before_iff] at * <;> omega

def run (z : Moment) : Nat → List Moment
  | 0 => [z]
  | n+1 => ⟨z.day,z.pos+(n+1)⟩::run z n

theorem includes (z n t) (d : Moment.day t=z.day) (l : z.pos≤t.pos) (r : t.pos≤z.pos+n) :
    t∈run z n := by
  have eq (u w : Moment) : u=w ↔ u.day=w.day ∧ u.pos=w.pos := by cases u;cases w;simp
  induction n with
  | zero =>
    have q : t=z := (eq ..).mpr ⟨d,by omega⟩
    simp [run,q]
  | succ n ih =>
    rw [run,List.mem_cons]
    by_cases e : t.pos≤z.pos+n
    · exact .inr (ih e)
    · exact .inl ((eq ..).mpr ⟨d,show t.pos=z.pos+(n+1) by omega⟩)

def dates (xs : List Moment) (n : Nat) := (Window.zero::xs).bind (run · n)

def encode (xs ys : List Moment) (t : Moment) : Moment :=
  let z := Window.lower t xs
  let w := z.pos + rank t ys
  ⟨z.day,if z.day=t.day then min w t.pos else w⟩

theorem inside (xs ys t) :
    (Window.lower t xs).through (encode xs ys t)=true ∧ (encode xs ys t).through t=true ∧
    (encode xs ys t).pos≤(Window.lower t xs).pos + rank t ys := by
  have e := Window.below t xs
  simp only [encode,Moment.through_iff,true_and] at *
  split <;> omega

theorem listed (xs ys n t) (h : List.length ys≤n) :
    encode xs ys t∈dates xs n := by
  have a := inside xs ys t
  have g := size t ys
  have l := Window.below t xs
  refine Joint.collect.mpr ⟨Window.lower t xs,List.mem_cons.mpr (Window.contained ..),?_⟩
  refine includes _ _ _ rfl ?_ (Nat.le_trans a.2.2 (Nat.add_le_add_left (Nat.le_trans g h) _))
  simp only [encode,Moment.through_iff] at *
  split <;> omega

theorem fixed (xs ys t) (h : t∈xs) : encode xs ys t=t := by
  cases t
  simp [encode,Window.fixed _ _ h]
  omega

theorem smaller (xs ys t u) (h : t.earlier u=true) (k : u∈xs ∨ u∈ys) :
    (encode xs ys t).earlier (encode xs ys u)=true := by
  have a := (inside xs ys t).2
  have b := (inside xs ys u).1
  rcases k with g|g
  · rw [fixed _ _ _ g]
    simp only [Moment.through_iff,Moment.before_iff] at *;omega
  by_cases w : (Window.lower u xs).through t=true
  · have d : (Window.lower u xs).through (Window.lower t xs)=true := by
      rcases Window.contained u xs with e|e
      · rw [e];simp [Window.zero,Moment.through_iff];omega
      exact Window.greatest _ _ _ e w
    have r := Window.monotone xs t u (by simp only [Moment.through_iff,Moment.before_iff] at *;omega)
    have p := strict t u ys h g
    simp only [encode,Moment.before_iff,Moment.through_iff] at *
    split <;> split <;> omega
  · simp only [Moment.through_iff,Moment.before_iff] at *
    omega

theorem order (xs ys t u) (a : t∈xs ∨ t∈ys) (b : u∈xs ∨ u∈ys) :
    (encode xs ys t).earlier (encode xs ys u)=t.earlier u ∧
    (encode xs ys t).through (encode xs ys u)=t.through u ∧
    (encode xs ys t=encode xs ys u ↔ t=u) := by
  rcases Moment.total t u with l|rfl|r
  · have h := smaller xs ys t u l b
    have m : t≠u := fun e => by rw [e] at l;simp [Moment.earlier] at l
    have q : encode xs ys t≠encode xs ys u := fun e => by rw [e] at h;simp [Moment.earlier] at h
    simp [l,h,Moment.through,m,q]
  · simp [Moment.earlier,Moment.through]
  have h := smaller xs ys u t r a
  have m : t≠u := fun e => by rw [e] at r;simp [Moment.earlier] at r
  have q : encode xs ys t≠encode xs ys u := fun e => by rw [e] at h;simp [Moment.earlier] at h
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,iff_of_false q m⟩ <;>
    simp only [Moment.through_iff,Moment.before_iff] at * <;> omega
end Dogma.Plural.External.Clock
