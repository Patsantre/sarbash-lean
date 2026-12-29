import Dogma.Consequences


set_option autoImplicit false
namespace Dogma.Plural.ShareBack

def plus (v : Nat) (xs : Table) : Table := xs.map (fun x => (x.1,x.2+v))
theorem distribute (v : Nat) (xs : Table) :
    sum (plus v xs) = sum xs + v * xs.length := by
  induction xs with
  | nil => simp [plus,sum]
  | cons x xs ih =>
    cases x
    simp only [plus,List.map,sum,List.length,Nat.mul_succ] at *
    omega

theorem everyShare (v : Nat) (xs : Table) (p : Person) (n : Nat) :
    (p,n) ∈ plus v xs ↔ ∃ a, (p,a) ∈ xs ∧ a+v=n := by
  simp only [plus,List.mem_map]
  constructor
  · rintro ⟨⟨q,a⟩,h,k⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact ⟨a,h,rfl⟩
  · rintro ⟨a,h,rfl⟩; exact ⟨(p,a),h,rfl⟩

theorem count (xs : Table) (p : Person) (h : Many.Distinct (xs.map Prod.fst))
    (e : p ∈ xs.map Prod.fst) : (others p xs).length+1 = xs.length := by
  have all (ys : Table) (a : p ∉ ys.map Prod.fst) : others p ys = ys := by
    induction ys with
    | nil => rfl
    | cons v vs ih =>
      obtain ⟨q,n⟩ := v
      simp only [List.map,List.mem_cons,not_or] at a
      have b : (q != p) = true := (bne_iff_ne _ _).mpr (Ne.symm a.1)
      unfold others at *
      simp [List.filter,b,ih a.2]
  induction xs with
  | nil => cases e
  | cons v vs ih =>
    obtain ⟨q,n⟩ := v
    cases h with
    | cons fresh d =>
      rcases List.mem_cons.mp e with a|a
      · subst p
        have k := all vs fresh
        unfold others at *
        simp [List.filter,k]
      · have b : (q != p) = true := (bne_iff_ne _ _).mpr (fun w => fresh (w.symm ▸ a))
        have k := ih d a
        unfold others at *
        simp [List.filter,b,k]

structure Failure where
  failed : Person
  paid : Nat
  ended : Bool
  deriving Repr, DecidableEq

def lost (xs : Table) (w : Failure) := byPerson w.failed xs - w.paid

def valid (xs : Table) (p : Person) (w : Failure) :=
  Many.distinct (xs.map Prod.fst) && decide (p ∈ xs.map Prod.fst) &&
    decide (w.failed ∈ xs.map Prod.fst) && p != w.failed && w.ended &&
    decide (w.paid ≤ byPerson w.failed xs)

def Eligible (xs : Table) (p : Person) (w : Failure) :=
  Many.Distinct (xs.map Prod.fst) ∧ p ∈ xs.map Prod.fst ∧ w.failed ∈ xs.map Prod.fst ∧
    p ≠ w.failed ∧ w.ended = true ∧ w.paid ≤ byPerson w.failed xs

theorem valid_iff (xs : Table) (p : Person) (w : Failure) :
    valid xs p w = true ↔ Eligible xs p w := by
  simp [valid,Eligible,Many.distinct_iff,and_assoc]

def supplement (xs : Table) (p : Person) (w : Failure) :=
  if valid xs p w then (Ratio.mk (lost xs w) (others w.failed xs).length).integer else none

theorem exact (xs : Table) (p : Person) (w : Failure) (v : Nat) :
    supplement xs p w = some v ↔
      Eligible xs p w ∧ 0 < xs.length-1 ∧ v * (xs.length-1) + w.paid = byPerson w.failed xs := by
  unfold supplement
  rw [←valid_iff]
  cases h : valid xs p w
  · simp
  · have a := (valid_iff ..).mp h
    have k := count xs w.failed a.1 a.2.2.1
    have b := a.2.2.2.2.2
    simp [integer_iff,show (others w.failed xs).length = xs.length-1 by omega,lost]
    omega

theorem conserved (xs : Table) (p : Person) (w : Failure) (v : Nat)
    (h : supplement xs p w = some v) :
    sum (plus v (others w.failed xs)) + w.paid = sum xs := by
  obtain ⟨a,_,d⟩ := (exact ..).mp h
  have c := count xs w.failed a.1 a.2.2.1
  have u := portions w.failed xs
  rw [distribute,show (others w.failed xs).length = xs.length-1 by omega]
  omega

def survive (xs : Table) (p : Person) (w : Failure) :=
  (supplement xs p w).map (fun v => others p (plus v (others w.failed xs)))

theorem recover (xs : Table) (p : Person) (w : Failure) (v : Nat) (h : supplement xs p w = some v)
    (q : Person) (n : Nat) :
    (q,n) ∈ (survive xs p w).getD [] ↔
      q ≠ p ∧ q ≠ w.failed ∧ ∃ a, (q,a) ∈ xs ∧ a+v = n := by
  simp only [survive,h,Option.map,Option.getD,others,List.mem_filter,everyShare,bne_iff_ne]
  constructor
  · rintro ⟨⟨a,⟨m,y⟩,u⟩,x⟩; exact ⟨x,y,a,m,u⟩
  · rintro ⟨x,y,a,m,u⟩; exact ⟨⟨a,⟨m,y⟩,u⟩,x⟩

end Dogma.Plural.ShareBack
