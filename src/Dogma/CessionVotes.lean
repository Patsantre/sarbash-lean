import Dogma.CessionBanBridge
set_option autoImplicit false
namespace Dogma.Cession.Votes



inductive Condition where
  | all
  | free
  | only (people : List Person)
  deriving DecidableEq, Repr

structure Pact where
  key : Key
  since : Moment
  effective : Bool
  names : Condition
  deriving DecidableEq, Repr

def controls (m : Move) (p : Pact) :=
  p.key == m.key && p.effective && p.since.through m.date

def binding (m : Move) (p : Option Pact) : Condition :=
  match p with
  | some a => if controls m a then a.names else .all
  | none => .all

inductive Group where
  | ordinary
  | shares
  | partnership (members : List Person)
  | joint (members : List Person) (regime : Option Pact)
  deriving DecidableEq, Repr

def complete (m : Move) (xs : List Person) :=
  Many.distinct xs && decide (m.old ∈ xs ∧ m.next ∉ xs ∧ 2 ≤ xs.length)

def others (m : Move) (xs : List Person) := xs.filter (· != m.old)

def members (m : Move) (xs : List Person) (c : Condition) : Option (List Person) :=
  match c with
  | .all => some (others m xs)
  | .free => some []
  | .only ps => if Many.distinct ps && ps.all (fun p => decide (p ∈ xs) && p != m.old) then
      some ps else none

def voters (m : Move) : Group → Option (List Person)
  | .ordinary | .shares => some []
  | .partnership xs => if complete m xs then some (others m xs) else none
  | .joint xs p =>
    if complete m xs && decide (m.debtor ∉ xs)
    then members m xs (binding m p)
    else none

theorem binding_iff (m : Move) (p : Pact) :
    controls m p = true ↔ p.key = m.key ∧ p.effective = true ∧ p.since.through m.date = true := by
  simp [controls,and_assoc]

theorem group_iff (m : Move) (xs : List Person) :
    complete m xs = true ↔ Many.Distinct xs ∧ m.old ∈ xs ∧ m.next ∉ xs ∧ 2 ≤ xs.length := by
  simp [complete,Many.distinct_iff]

theorem joint_iff (m : Move) (xs : List Person) (p : Option Pact) (ys : List Person) :
    voters m (.joint xs p) = some ys ↔
    complete m xs = true ∧ m.debtor ∉ xs ∧
      ((binding m p = .all ∧ others m xs = ys) ∨
       (binding m p = .free ∧ ys = []) ∨
       (binding m p = .only ys ∧ Many.Distinct ys ∧ ∀ x ∈ ys, x ∈ xs ∧ x ≠ m.old)) := by
  unfold voters
  cases h : binding m p <;> simp [h,members,Many.distinct_iff,List.all_eq_true,and_assoc]
  · intro _ _; exact eq_comm
  · by_cases v : complete m xs = true ∧ m.debtor ∉ xs
    · simp [v.1,v.2,Many.distinct_iff,List.all_eq_true,and_assoc]
      constructor
      · rintro ⟨c,d,rfl⟩; exact ⟨rfl,c,d⟩
      · rintro ⟨rfl,c,d⟩; exact ⟨c,d,rfl⟩
    · rw [if_neg v];simp [←and_assoc,v]

def missing (m : Move) (t : Moment) (sig : List Approval) (people : List Person) :=
  people.filter (fun p => !yes m p t sig)

theorem missing_iff (m : Move) (t : Moment) (sig : List Approval) (people : List Person) (p : Person) :
    p ∈ missing m t sig people ↔ p ∈ people ∧
      ¬ ∃ a, a ∈ sig ∧ a.transfer = m ∧ a.voter = p ∧ a.date.through t = true := by
  simp [missing,List.mem_filter,←yes_iff]

def signedByAll (m : Move) (t : Moment) (sig : List Approval) (g : Group) :=
  (voters m g).any fun xs => xs.all (fun p => yes m p t sig)

theorem all_iff (m : Move) (t : Moment) (sig : List Approval) (g : Group) :
    signedByAll m t sig g = true ↔
      ∃ xs, voters m g = some xs ∧ ∀ p ∈ xs, ∃ a, a ∈ sig ∧
        a.transfer = m ∧ a.voter = p ∧ a.date.through t = true := by
  unfold signedByAll;cases voters m g <;> simp [Option.any,List.all_eq_true,yes_iff]

theorem usual (m : Move) (t : Moment) (sig : List Approval) (xs : List Person) (p : Option Pact)
    (h : binding m p = .all) :
    signedByAll m t sig (.joint xs p) = true ↔
    complete m xs = true ∧ m.debtor ∉ xs ∧ ∀ a ∈ xs, a ≠ m.old → yes m a t sig = true := by
  rw [all_iff];simp [joint_iff,h,others,List.mem_filter,←yes_iff,and_assoc]

theorem partnership (m : Move) (t : Moment) (sig : List Approval) (xs : List Person) :
    signedByAll m t sig (.partnership xs) = true ↔
    complete m xs = true ∧ ∀ a ∈ xs, a ≠ m.old → yes m a t sig = true := by
  unfold signedByAll voters
  cases h : complete m xs <;>
    simp [h,Option.any,others,List.mem_filter,List.all_eq_true]

theorem later (m : Move) (t k : Moment) (sig : List Approval) (g : Group)
    (h : t.through k = true) (ok : signedByAll m t sig g = true) :
    signedByAll m k sig g = true := by
  obtain ⟨xs,v,w⟩ := (all_iff ..).mp ok
  exact (all_iff ..).mpr ⟨xs,v,fun p q =>
    (yes_iff ..).mp (continued m p t k sig h ((yes_iff ..).mpr (w p q)))⟩
end Dogma.Cession.Votes
