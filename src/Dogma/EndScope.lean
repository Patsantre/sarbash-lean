import Dogma.Unilateral
import Dogma.OffsetConditions



set_option autoImplicit false
namespace Dogma.EndScope

inductive Purpose where | achieved | changed | failed
  deriving Repr, DecidableEq
structure Obligation where
  bond : Bond
  kind : Nat
  divisibleAct : Bool
  individual : Bool
  goal : Purpose
  deriving Repr, DecidableEq

inductive View where | act | thing
  deriving Repr, DecidableEq
structure Segment where
  low : Nat
  high : Nat
  deriving Repr, DecidableEq

def divisible (v : View) (a : Obligation) :=
  a.divisibleAct && (v == .act || !a.individual)

def inside (v : View) (a : Obligation) (s : Segment) :=
  decide (s.low ≤ s.high) && decide (s.high ≤ a.bond.units) &&
  (divisible v a || (s.low == 0 && s.high == a.bond.units))

def Portion (v : View) (a : Obligation) (s : Segment) :=
  s.low ≤ s.high ∧ s.high ≤ a.bond.units ∧
  (s.low ≠ 0 ∨ s.high ≠ a.bond.units →
    a.divisibleAct = true ∧ (v = .thing → a.individual = false))

theorem inside_iff (v : View) (a : Obligation) (s : Segment) :
    inside v a s = true ↔ Portion v a s := by
  cases v <;> cases g : a.divisibleAct <;> cases e : a.individual <;>
    simp [inside,Portion,divisible,g,e,and_assoc]

def whole (a : Obligation) : Segment := ⟨0,a.bond.units⟩

theorem indivisible (a : Obligation) (s : Segment) (g : a.divisibleAct = false) :
    inside .act a s = true ↔ s = whole a := by
  cases s
  simp [whole,inside,divisible,g]
  omega

def covers (s : Segment) (n : Nat) := decide (s.low ≤ n) && decide (n < s.high)
def removed (ss : List Segment) (n : Nat) := ss.any fun s => covers s n

theorem removed_iff (ss : List Segment) (n : Nat) :
    removed ss n = true ↔ ∃ s ∈ ss, s.low ≤ n ∧ n < s.high := by
  simp [removed,covers,List.any_eq_true]

theorem no_repeat (s : Segment) (ss : List Segment) (n : Nat) :
    removed (s::s::ss) n = removed (s::ss) n := by
  simp only [removed,List.any_cons]
  cases covers s n <;> rfl

inductive Mode where | mutual | request | refusal | objective
  deriving Repr, DecidableEq

structure Basis where
  instrument : Unilateral.Ground
  limitedTo : Option Nat
  address : Key
  method : Mode
  valid : Bool
  deriving Repr, DecidableEq

structure Event where
  key : Key
  method : Mode
  occurred : Moment
  party : Person
  acceptedByOther : Bool
  reached : Bool
  followProcedure : Bool
  deriving Repr, DecidableEq

inductive Reading where | express | referral
  deriving Repr, DecidableEq

def source (r : Reading) (g : Unilateral.Ground) (m : Mode) :=
  m != .request || g != .regulation || r == .referral

theorem source_iff (r : Reading) (g : Unilateral.Ground) (m : Mode) :
    source r g m = true ↔ m = .request →
      g = .code ∨ g = .statute ∨ g = .agreement ∨ (g = .regulation ∧ r = .referral) := by
  cases r <;> cases g <;> cases m <;> decide

def fits (a : Obligation) (b : Basis) (e : Event) :=
  b.valid && b.address == a.bond.key && e.key == b.address && e.method == b.method &&
    (b.limitedTo.isNone || b.limitedTo == some a.kind)

def Linked (a : Obligation) (b : Basis) (e : Event) :=
  b.valid = true ∧ b.address = a.bond.key ∧ e.key = a.bond.key ∧ e.method = b.method ∧
  (∀ k, b.limitedTo = some k → a.kind = k)

theorem linked_iff (a : Obligation) (b : Basis) (e : Event) : fits a b e = true ↔ Linked a b e := by
  unfold fits Linked
  cases b.limitedTo <;> simp [and_assoc]
  · intro _ h _; rw [h]
  · intro _ h; rw [h]; simp [eq_comm]

def performed (a : Obligation) (e : Event) (cut : Moment) :=
  e.occurred.through cut && e.followProcedure && (e.method == .objective ||
    ((e.party == a.bond.debtor || e.party == a.bond.creditor) && e.reached &&
      (e.method != .mutual || e.acceptedByOther)))

def Occurred (a : Obligation) (e : Event) (cut : Moment) :=
  e.occurred.through cut = true ∧ e.followProcedure = true ∧
    (e.method ≠ .objective → (e.party = a.bond.debtor ∨ e.party = a.bond.creditor) ∧
      e.reached = true ∧ (e.method = .mutual → e.acceptedByOther = true))

theorem performed_iff (a : Obligation) (e : Event) (cut : Moment) :
    performed a e cut = true ↔ Occurred a e cut := by
  unfold performed Occurred
  cases e.method <;> simp [and_assoc]



def finish (v : View) (r : Reading) (a : Obligation) (bs : List Basis)
    (e : Event) (s : Segment) (cut : Moment) : Option Nat :=
  if inside v a s && decide (s.low < s.high) && performed a e cut &&
      bs.any (fun b => fits a b e && source r b.instrument e.method)
  then some (a.bond.units-(s.high-s.low)) else none

def Terminated (v : View) (r : Reading) (a : Obligation) (bs : List Basis)
    (e : Event) (s : Segment) (cut : Moment) (n : Nat) :=
  Portion v a s ∧ s.low < s.high ∧ Occurred a e cut ∧
    (∃ b ∈ bs, Linked a b e ∧ (e.method = .request →
      b.instrument = .code ∨ b.instrument = .statute ∨ b.instrument = .agreement ∨
      (b.instrument = .regulation ∧ r = .referral))) ∧ n+(s.high-s.low) = a.bond.units

theorem finish_iff (v : View) (r : Reading) (a : Obligation) (bs : List Basis)
    (e : Event) (s : Segment) (cut : Moment) (n : Nat) :
    finish v r a bs e s cut = some n ↔ Terminated v r a bs e s cut n := by
  unfold finish Terminated
  constructor
  · intro h; split at h
    · next g =>
      simp only [Bool.and_eq_true,inside_iff,decide_eq_true_eq,performed_iff,
        List.any_eq_true,linked_iff,source_iff,and_assoc] at g
      cases h
      have z := g.1.2.1
      exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2,by omega⟩
    · cases h
  · rintro ⟨p,h,t,u,x⟩
    rw [if_pos (by simp only [Bool.and_eq_true,inside_iff,decide_eq_true_eq,performed_iff,
        List.any_eq_true,linked_iff,source_iff,and_assoc]; exact ⟨p,h,t,u⟩)]
    exact congrArg some (by omega)

theorem motive (v : View) (r : Reading) (a : Obligation) (bs : List Basis)
    (e : Event) (s : Segment) (cut : Moment) (z : Purpose) :
    finish v r {a with goal:=z} bs e s cut = finish v r a bs e s cut := by rfl

end Dogma.EndScope
