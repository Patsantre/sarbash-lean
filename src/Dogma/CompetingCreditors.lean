import Dogma.BenefitCertificate



set_option autoImplicit false
namespace Dogma

namespace Competition

structure Rights where
  original : Nat
  successor : Nat
  deriving Repr, DecidableEq

structure Award where
  old : Nat
  fresh : Nat
  deriving Repr, DecidableEq

inductive Priority where | originalFirst | ratio | protectsAlone
  deriving Repr, DecidableEq

def capacity (r : Rights) (pool : Nat) := min pool (r.original+r.successor)

def faithful (v : Priority) (r : Rights) (pool : Nat) (x : Award) :=
  match v with
  | .originalFirst => x.fresh == 0 || x.old == r.original
  | .ratio => decide (x.fresh*r.original ≤ x.old*r.successor)
  | .protectsAlone => decide (min pool r.original ≤ x.old)

def priority (v : Priority) (r : Rights) (pool : Nat) (x : Award) : Prop :=
  match v with
  | .originalFirst => x.fresh = 0 ∨ x.old = r.original
  | .ratio => x.fresh*r.original ≤ x.old*r.successor
  | .protectsAlone => min pool r.original ≤ x.old

theorem rule_iff (v : Priority) (r : Rights) (pool : Nat) (x : Award) :
    faithful v r pool x = true ↔ priority v r pool x := by
  cases v <;> simp [faithful,priority]

def Allowed (v : Priority) (r : Rights) (pool : Nat) (x : Award) :=
  x.old ≤ r.original ∧ x.fresh ≤ r.successor ∧
    x.old+x.fresh = capacity r pool ∧ priority v r pool x

def outcomes (v : Priority) (r : Rights) (pool : Nat) :=
  let n := capacity r pool
  ((throughZero n).map fun k => Award.mk (n-k) k).filter fun x =>
    decide (x.old ≤ r.original) && decide (x.fresh ≤ r.successor) && faithful v r pool x

theorem all_iff (v : Priority) (r : Rights) (pool : Nat) (x : Award) :
    x ∈ outcomes v r pool ↔ Allowed v r pool x := by
  simp only [outcomes,List.mem_filter,List.mem_map,throughZero_iff,Bool.and_eq_true,
    rule_iff,decide_eq_true_eq,Allowed]
  constructor
  · rintro ⟨⟨n,h,rfl⟩,⟨a,b⟩,c⟩
    exact ⟨a,b,Nat.sub_add_cancel h,c⟩
  · rintro ⟨a,b,k,c⟩
    refine ⟨⟨x.fresh,by omega,?_⟩,⟨a,b⟩,c⟩
    cases x
    simp at *
    omega

def first (r : Rights) (pool : Nat) :=
  Award.mk (min r.original pool) (min r.successor (pool-r.original))

theorem first_iff (r : Rights) (pool : Nat) (x : Award) :
    x ∈ outcomes .originalFirst r pool ↔ first r pool = x := by
  rw [all_iff]
  cases x
  simp [Allowed,priority,capacity,first]
  omega

theorem alone_iff (r : Rights) (pool : Nat) (x : Award) :
    x ∈ outcomes .protectsAlone r pool ↔ x ∈ outcomes .originalFirst r pool := by
  simp only [all_iff,Allowed,priority,capacity]
  omega

theorem insufficient (r : Rights) (pool : Nat) (x : Award) (v : Priority)
    (h : x ∈ outcomes v r pool) (low : pool < r.original+r.successor) :
    x.old < r.original ∨ x.fresh < r.successor := by
  obtain ⟨_,_,eq,_⟩ := (all_iff _ _ _ _).mp h
  unfold capacity at eq
  omega

theorem witness (r : Rights) (pool : Nat) :
    ∃ x, x ∈ outcomes .originalFirst r pool ∧ x ∈ outcomes .protectsAlone r pool := by
  have h := (first_iff r pool _).mpr rfl
  exact ⟨_,h,(alone_iff r pool _).mpr h⟩

theorem no_preference :
    ⟨20,20⟩ ∈ outcomes .ratio ⟨50,50⟩ 40 ∧
    ⟨20,20⟩ ∉ outcomes .originalFirst ⟨50,50⟩ 40 ∧
    ⟨20,20⟩ ∉ outcomes .protectsAlone ⟨50,50⟩ 40 ∧
    ⟨19,21⟩ ∉ outcomes .ratio ⟨50,50⟩ 40 ∧
    ⟨40,0⟩ ∈ outcomes .originalFirst ⟨50,50⟩ 40 ∧
    ⟨40,0⟩ ∈ outcomes .ratio ⟨50,50⟩ 40 := by
  simp only [all_iff,Allowed,priority]; decide

def after (r : Rights) (x : Award) : Rights := ⟨r.original-x.old,r.successor-x.fresh⟩

structure Both where
  security : Award
  money : Award
  shortfall : Rights
  deriving Repr, DecidableEq



def secured (r : Rights) (transferred : Bool) : Rights :=
  ⟨r.original,if transferred then r.successor else 0⟩

def combined (v : Priority) (r : Rights) (passes : Bool) (cap funds : Nat) :=
  (outcomes v (secured r passes) cap).bind fun a =>
    (outcomes v (after r a) funds).map fun b => Both.mk a b (after (after r a) b)

def Fits (v : Priority) (r : Rights) (passes : Bool) (cap funds : Nat) (b : Both) :=
  Allowed v (secured r passes) cap b.security ∧
  Allowed v (after r b.security) funds b.money ∧
  b.shortfall = after (after r b.security) b.money

theorem both_iff (v : Priority) (r : Rights) (passes : Bool) (cap funds : Nat) (b : Both) :
    b ∈ combined v r passes cap funds ↔ Fits v r passes cap funds b := by
  simp only [combined,Joint.collect,List.mem_map,all_iff,Fits]
  constructor
  · rintro ⟨a,h,x,g,rfl⟩
    exact ⟨h,g,rfl⟩
  · rintro ⟨h,g,rest⟩
    exact ⟨_,h,_,g,by cases b; simp_all⟩

theorem stock {v : Priority} {r : Rights} {passes : Bool} {cap funds : Nat} {b : Both}
    (h : b ∈ combined v r passes cap funds) :
    b.security.old + b.money.old + b.shortfall.original = r.original ∧
    b.security.fresh + b.money.fresh + b.shortfall.successor = r.successor ∧
    b.security.old+b.security.fresh ≤ cap ∧ b.money.old+b.money.fresh ≤ funds := by
  obtain ⟨h,g,z⟩ := (both_iff _ _ _ _ _ _).mp h
  simp only [Allowed,capacity,secured,after] at h g z
  rw [z]
  cases passes <;> simp at * <;> omega




def cleared (law : Replacement.Reading) (f : Replacement.Facts) (l : Replacement.Limits)
    (x : Replacement.Attributes) :=
  if Replacement.Benefit.agrees .someValue f || Replacement.Benefit.agrees .equivalent f then
    Replacement.issue law f l x
  else none

open Replacement.Benefit in
theorem cleared_iff (law f l x p) : cleared law f l x=some p ↔
    (Compatible .someValue f ∨ Compatible .equivalent f) ∧ Replacement.issue law f l x=some p := by
  cases a : agrees .someValue f <;> cases b : agrees .equivalent f <;>
    simp [cleared,←agrees_iff,a,b]

open Replacement.Benefit in
theorem byReading (law f l x p) : cleared law f l x=some p ↔
    ∃ m,extract m law f l x=some p := by
  simp only [cleared_iff,produced]
  constructor
  · rintro ⟨h|h,w⟩
    · exact ⟨.someValue,h,w⟩
    · exact ⟨.equivalent,h,w⟩
  · rintro ⟨_|_,u,v⟩
    · exact ⟨.inl u,v⟩
    · exact ⟨.inr u,v⟩

def onRights (v : Priority) (f : Replacement.Facts) (law : Replacement.Reading)
    (l : Replacement.Limits) (x : Replacement.Attributes) (cap funds : Nat) :=
  (cleared law f l x).toList.bind fun p =>
    combined v ⟨p.remaining,p.acquired.units⟩ p.terms.security.isSome
      (if x.security.isSome then cap else 0) funds

theorem tied (v : Priority) (f : Replacement.Facts) (law : Replacement.Reading)
    (l : Replacement.Limits) (x : Replacement.Attributes) (cap funds : Nat) (b : Both) :
    b ∈ onRights v f law l x cap funds ↔
    ∃ p, cleared law f l x = some p ∧
      Fits v ⟨p.remaining,p.acquired.units⟩ p.terms.security.isSome
        (if x.security.isSome then cap else 0) funds b := by
  rw [onRights,Joint.collect]
  cases cleared law f l x <;> simp [Option.toList,both_iff]

open Replacement in
theorem two_funds :
    ⟨⟨60,10⟩,⟨0,30⟩,⟨0,0⟩⟩ ∈
        onRights .originalFirst (initiativePayment 40) .explanation {} details 70 100 ∧
    ⟨⟨60,0⟩,⟨0,40⟩,⟨0,0⟩⟩ ∈
        onRights .originalFirst (initiativePayment 40) .explanation
          {agreementKeepsSecurity:=true} details 70 100 ∧
    ⟨⟨60,10⟩,⟨0,40⟩,⟨0,0⟩⟩ ∉
        onRights .originalFirst (initiativePayment 40) .explanation {} details 70 100 := by
  simp only [onRights,issue,initiativePayment,details]
  decide
end Competition
end Dogma
