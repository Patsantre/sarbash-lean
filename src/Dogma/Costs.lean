import Dogma.Quality
import Dogma.Redistribution




set_option autoImplicit false
namespace Dogma.Costs

inductive Basis where
  | law | act | contract | nature | practice | usual
  deriving DecidableEq, Repr

structure Allocation where
  source : Basis
  person : Person
  deriving DecidableEq, Repr

def choices (b : Bond) : List Allocation → List Person
  | [] => [b.debtor]
  | xs => xs.map (·.person)

theorem choice_iff (b : Bond) (xs : List Allocation) (p : Person) :
    p ∈ choices b xs ↔
      (xs = [] ∧ p = b.debtor) ∨ ∃ a ∈ xs, a.person = p := by
  cases xs with
  | nil => simp [choices]
  | cons a l => rw [choices,List.mem_map]; simp

theorem default_iff (b : Bond) (xs : List Allocation) :
    (∀ p ∈ choices b xs, p = b.debtor) ↔
      ∀ a ∈ xs, a.person = b.debtor := by
  constructor
  · exact fun h a ha => h _ ((choice_iff b xs _).mpr (.inr ⟨a,ha,rfl⟩))
  · intro h p hp
    rcases (choice_iff _ _ _).mp hp with ⟨_,h⟩|⟨a,ha,rfl⟩
    · exact h
    · exact h _ ha

structure Freight where
  needed : Nat
  specified : Option Nat
  destination : Nat
  undertaking : List Nat
  expense : Nat
  deriving DecidableEq, Repr

def partOf (f : Freight) := f.destination ∈ f.undertaking
def deliverToNeed (f : Freight) := f.needed == f.destination

def bill (b : Bond) (f : Freight) (xs : List Allocation) :=
  if f.destination ∈ f.undertaking then
    (choices b xs).map fun p => (p,f.expense)
  else []

theorem bill_iff (b : Bond) (f : Freight) (xs : List Allocation) (p : Person) (n : Nat) :
    (p,n) ∈ bill b f xs ↔ partOf f ∧ n = f.expense ∧
      ((xs = [] ∧ p = b.debtor) ∨ ∃ a ∈ xs, a.person = p) := by
  rw [← choice_iff]
  simp only [bill,partOf]
  split
  · next h =>
      rw [List.mem_map]
      constructor
      · rintro ⟨a,ha,he⟩
        cases he
        exact ⟨h,rfl,ha⟩
      · rintro ⟨_,rfl,hp⟩
        exact ⟨p,hp,rfl⟩
  · next h => simp [h]

theorem address_silent (b : Bond) (f : Freight) (s : Option Nat) (xs : List Allocation) :
    bill b {f with specified:=s} xs = bill b f xs := rfl



def readings (b : Bond) (statute clause mandatory : Bool) : List Allocation :=
  if statute && mandatory then [⟨.law,b.debtor⟩]
  else if clause then [⟨.contract,b.creditor⟩]
  else if statute then [⟨.law,b.debtor⟩]
  else []

def candidates (b : Bond) (f : Freight) (law : Bool) (clause force : Evidence) :=
  clause.options.bind fun c =>
    force.options.bind fun m => bill b f (readings b law c m)

theorem candidates_iff (b : Bond) (f : Freight) (law : Bool) (clause force : Evidence)
    (p : Person) (n : Nat) :
    (p,n) ∈ candidates b f law clause force ↔
    ∃ c m, clause.allows c = true ∧ force.allows m = true ∧ partOf f ∧ n = f.expense ∧
      p = (if c ∧ ¬(law ∧ m) then b.creditor else b.debtor) := by
  simp only [candidates,Joint.collect,Evidence.option_iff,bill_iff,← choice_iff]
  have answer (c m : Bool) : p ∈ choices b (readings b law c m) ↔
      p = (if c ∧ ¬(law ∧ m) then b.creditor else b.debtor) := by
    cases c <;> cases m <;> cases law <;> simp [readings,choices]
  simp only [answer]
  exact ⟨fun ⟨c,h,m,k,u⟩ => ⟨c,m,h,k,u⟩,fun ⟨c,m,h,k,u⟩ => ⟨c,h,m,k,u⟩⟩

def cargo (n : Nat) : Freight := ⟨7,none,7,[7],n⟩
def sale := Quality.goods.claim

theorem exceptions :
    deliverToNeed (cargo 12) = true ∧ (cargo 12).specified = none ∧
    bill sale (cargo 12) [] = [(10,12)] ∧
    bill sale (cargo 12) [⟨.nature,20⟩] = [(20,12)] ∧
    bill sale (cargo 12) [⟨.act,20⟩] = [(20,12)] ∧
    bill sale (cargo 12) [⟨.practice,20⟩] = [(20,12)] ∧
    bill sale (cargo 12) [⟨.usual,20⟩] = [(20,12)] ∧
    bill sale {cargo 12 with destination:=9,specified:=some 9} [] = [] ∧
    bill sale (cargo 0) [] = [(10,0)] := by decide

theorem competing :
    candidates sale (cargo 12) true .yes .unknown = [(20,12),(10,12)] ∧
    candidates sale (cargo 12) false .unknown .no = [(10,12),(20,12)] ∧
    candidates sale (cargo 12) false .yes .unknown = [(20,12),(20,12)] ∧
    candidates sale (cargo 12) true .conflict .yes = [] := by decide

end Dogma.Costs
