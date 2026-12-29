import Dogma.BackingInvalid




set_option autoImplicit false
namespace Dogma.Backing.Main
open Obligations.Security

structure File where
  bond : Bond
  start : Moment
  due : Moment
  cut : Moment
  events : List (Item Delivery)
  binding : Evidence
  deriving Repr, DecidableEq

variable (x : File)



def ready :=
  x.bond.basis == .agreement && x.bond.debtor != x.bond.creditor &&
    decide (0 < x.bond.units) && x.start.through x.due && x.start.through x.cut &&
    Trace.ordered x.events && x.events.all fun e =>
      !x.bond.direct e || x.start.through e.time

def Admissible :=
  x.bond.basis=.agreement ∧ x.bond.debtor≠x.bond.creditor ∧ 0<x.bond.units ∧
    x.start.through x.due=true ∧ x.start.through x.cut=true ∧
    Trace.Admissible x.events ∧ ∀ e ∈ x.events, Qualifies x.bond e → x.start.through e.time=true

theorem ready_iff : ready x=true ↔ Admissible x := by
  simp only [ready,Admissible,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Trace.ordered_iff,
    decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',and_assoc,←direct_iff]
  have rule (a b : Bool) : (a=false ∨ b=true) ↔ (a=true → b=true) := by cases a <;> simp
  simp only [rule]

structure Content where
  terms : Bond
  ledger : Account
  due : Moment
  demand : Option Bond
  deriving Repr, DecidableEq

def ask (n : Nat) : Option Bond :=
  if x.due.through x.cut && decide (0<n) then some {x.bond with units:=n} else none

def view : Content :=
  let a := balance x.bond x.cut x.events
  ⟨x.bond,a,x.due,ask x a.openAmount⟩

def Demand (a : Account) (d : Option Bond) :=
  (x.due.through x.cut=true ∧ 0<a.openAmount ∧ d=some {x.bond with units:=a.openAmount}) ∨
  ((x.due.through x.cut=false ∨ a.openAmount=0) ∧ d=none)

def Described (z : Content) :=
  z.terms=x.bond ∧ z.due=x.due ∧
    (∃ n, Received x.bond x.cut x.events n ∧ Balances x.bond.units n z.ledger) ∧
    Demand x z.ledger z.demand

theorem ask_iff (a : Account) (d) : ask x a.openAmount=d ↔ Demand x a d := by
  cases k : x.due.through x.cut <;> by_cases h : a.openAmount=0 <;>
    simp [ask,Demand,k,h,Nat.pos_of_ne_zero,eq_comm]

theorem view_iff (z) : view x=z ↔ Described x z := by
  cases z with
  | mk b a t d =>
    simp only [view,Content.mk.injEq,Described,←balance_iff,←ask_iff]
    constructor
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem claim_iff (b) :
    (view x).demand=some b ↔ x.due.through x.cut=true ∧
      ∃ n, Received x.bond x.cut x.events n ∧ n<x.bond.units ∧
        b={x.bond with units:=x.bond.units-n} := by
  change ask x (balance x.bond x.cut x.events).openAmount=some b ↔ _
  rw [ask_iff]
  simp only [Demand,Option.some.injEq,←received_iff,balance,settle]
  have sub (a n : Nat) : 0<a-n ↔ n<a := by omega
  simp only [sub]
  constructor
  · rintro (⟨p,k,rfl⟩|⟨_,e⟩)
    · exact ⟨p,_,rfl,k,rfl⟩
    · contradiction
  · rintro ⟨p,n,rfl,k,rfl⟩
    exact .inl ⟨p,k,rfl⟩

theorem restraint (h : x.bond.conduct=.abstain) :
    (view x).demand=some x.bond ↔ x.due.through x.cut=true ∧ 0<x.bond.units := by
  have empty (xs : List (Item Delivery)) : volume x.bond x.cut xs=0 := by
    induction xs with
    | nil => rfl
    | cons e es ih => simp [volume,Bond.direct,h,ih]
  rw [claim_iff]
  simp [←received_iff,empty]

end Dogma.Backing.Main
