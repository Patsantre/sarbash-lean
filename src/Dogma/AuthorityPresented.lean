import Dogma.InstalmentDays
import Dogma.AuthorityRangesLiability
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.Verification.CitizenWait.Share.Ranges.Presented
open Company.Hold (Step)


structure Paper where
  grant : Company.Grant
  terms : Sheet
  divisible : Evidence

def inside (p : Paper) (n : Nat) :=
  p.terms.any fun a => a.any (·.covers n)

def Written (p : Paper) (n : Nat) :=
  ∃ a : Redress.Delay.Part, some a ∈ p.terms ∧ a.lo ≤ n ∧ n < a.hi

theorem inside_iff (p n) : inside p n = true ↔ Written p n := by
  simp only [inside,Written,List.any_eq_true]
  constructor
  · rintro ⟨a,m,h⟩
    cases a with
    | none => contradiction
    | some a => exact ⟨a,m,of_decide_eq_true h⟩
  · rintro ⟨a,m,h⟩
    exact ⟨some a,m,decide_eq_true h⟩

def fits (p : Paper) (f : File) (x : Item Delivery) (n : Nat) (s : Bool) (t : Moment) :=
  p.grant == f.g && p.grant.debt == f.p.bond && p.grant.representative == f.p.named &&
  p.divisible == .yes && valid f.p.bond.units p.terms && inside p n &&
  (List.range (credit f x t s).credited).all (inside p)

def ScopeOf (p : Paper) (f : File) (x : Item Delivery) (n : Nat) (s : Bool) (t : Moment) :=
  p.grant = f.g ∧ p.grant.debt = f.p.bond ∧ p.grant.representative = f.p.named ∧
  p.divisible = .yes ∧ Valid f.p.bond.units p.terms ∧ Written p n ∧
  ∀ i, i < (credit f x t s).credited → Written p i

theorem fits_iff (p f x n s t) : fits p f x n s t = true ↔ ScopeOf p f x n s t := by
  simp [fits,ScopeOf,valid_iff,inside_iff,List.all_eq_true,Dogma.Overdue.Parts.range,and_assoc]

def read (p : Paper) (r : Reading) (b : Bool) (f : File) (x : Item Delivery)
    (gs : List Gap) (n : Nat) (s : Bool) (t : Moment) : Option Finding :=
  if fits p f x n s t then analyze r b f x gs n s t else none

theorem read_iff (p r b f x gs n s t y) : read p r b f x gs n s t = some y ↔
    ScopeOf p f x n s t ∧ Applicable r f x n s t ∧ Answer r b f x gs n s t y := by
  by_cases a : fits p f x n s t = true
  · simp [read,a,(fits_iff ..).mp a,analyze_iff]
  · simp [read,a,← fits_iff]

theorem refused (p r b f x gs n s t) : read p r b f x gs n s t = none ↔
    ¬(ScopeOf p f x n s t ∧ Applicable r f x n s t) := by
  unfold read
  split
  next h => simp [missing_iff,(fits_iff ..).mp h]
  next h => simp [← fits_iff,h]

theorem moves (p r b f x gs n s t) (m : Step) :
    (∃ y, read p r b f x gs n s t = some y ∧ m ∈ y.steps) ↔
    ScopeOf p f x n s t ∧ Applicable r f x n s t ∧ MayWait r f x n s t ∧
      (m = .defer ∨ m = .ask .fromPrincipal ∨ m = .ask .sealed) := by
  constructor
  · rintro ⟨y,e,i⟩
    have h := (read_iff ..).mp e
    have u := (analyze_iff ..).mpr h.2
    exact ⟨h.1,h.2.1,(steps_iff _ _ _ _ _ _ _ _ _ _ u).mp i⟩
  · rintro ⟨p0,a,d⟩
    have h : analyze r b f x gs n s t = some (outcome r b f x gs n s t) := by
      exact if_pos ((eligible_iff ..).mpr a)
    exact ⟨_,(read_iff ..).mpr ⟨p0,(analyze_iff ..).mp h⟩,
      (steps_iff _ _ _ _ _ _ _ _ _ _ h).mpr d⟩

theorem outside {p f x n s t} (h : ¬Written p n) (r b gs) :
    read p r b f x gs n s t = none :=
  (refused ..).mpr fun y => h y.1.2.2.2.2.2.1

theorem overpayment {p f x n s t i} (h : i < (credit f x t s).credited)
    (missing : ¬Written p i) (r b gs) :
    read p r b f x gs n s t = none :=
  (refused ..).mpr fun y => missing (y.1.2.2.2.2.2.2 _ h)

end Dogma.Verification.CitizenWait.Share.Ranges.Presented
