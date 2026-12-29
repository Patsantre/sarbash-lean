import Dogma.Performance



set_option autoImplicit false
namespace Dogma
structure Scale where
  numerator : Nat
  denominator : Nat
  deriving Repr, DecidableEq

def Scale.exact (s : Scale) (n : Nat) : Option Nat :=
  if 0 < s.denominator ∧ (n*s.numerator)%s.denominator = 0 then
    some (n*s.numerator / s.denominator)
  else none

theorem Scale.exact_iff (s : Scale) (n x : Nat) :
    s.exact n = some x ↔ 0 < s.denominator ∧ x*s.denominator = n*s.numerator := by
  unfold Scale.exact
  constructor
  · intro h
    split at h
    · next g =>
      cases h
      exact ⟨g.1,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero g.2)⟩
    · cases h
  · rintro ⟨g,q⟩
    have a := Nat.div_eq_of_eq_mul_left g q.symm
    have m : (n*s.numerator)%s.denominator = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨x,q.symm.trans (Nat.mul_comm _ _)⟩
    simp [g,m,a]

theorem Scale.missing_iff (s : Scale) (n : Nat) :
    s.exact n = none ↔ ¬∃ x, 0 < s.denominator ∧ x*s.denominator = n*s.numerator := by
  simp only [← exact_iff]
  cases s.exact n <;> simp

namespace Currency
inductive Unit where | foreign (id : Nat) | account (id : Nat)
  deriving Repr, DecidableEq
inductive Source where | official | special (id : Nat)
  deriving Repr, DecidableEq
structure Clause where
  source : Option Source := none
  day : Option Nat := none
  deriving Repr, DecidableEq
structure Fixing where
  unit : Unit
  source : Source
  day : Nat
  deriving Repr, DecidableEq

inductive Interpretation where | fields | pair
  deriving Repr, DecidableEq

def resolve {α : Type} [DecidableEq α] (fallback : α) : Option α → Option α → Option α
  | none,none => some fallback
  | some a,none => some a
  | none,some b => some b
  | some a,some b => if a == b then some a else none

def Agreed {α : Type} (fallback : α) (law terms : Option α) (x : α) :=
  (law = none ∧ terms = none → x = fallback) ∧
    (∀ a, law = some a → x = a) ∧ (∀ b, terms = some b → x = b)

theorem resolve_iff {α : Type} [DecidableEq α] (f : α) (l a : Option α) (x : α) :
    resolve f l a = some x ↔ Agreed f l a x := by
  cases l <;> cases a <;> simp [resolve,Agreed]
  all_goals try exact eq_comm
  constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

def allowed (i : Interpretation) (l a : Clause) :=
  i == .fields ||
    ((l.source.isSome || a.source.isSome) == (l.day.isSome || a.day.isSome))

def fixing (i : Interpretation) (u : Unit) (paid : Nat) (l a : Clause) :=
  if allowed i l a then do
    let f ← resolve .official l.source a.source
    let d ← resolve paid l.day a.day
    some (Fixing.mk u f d)
  else none

def Consistent (i : Interpretation) (u : Unit) (paid : Nat) (l a : Clause) (k : Fixing) :=
  (i = .fields ∨ ((l.source ≠ none ∨ a.source ≠ none) ↔ (l.day ≠ none ∨ a.day ≠ none))) ∧
  k.unit = u ∧ Agreed .official l.source a.source k.source ∧ Agreed paid l.day a.day k.day

theorem allowed_iff (i : Interpretation) (l a : Clause) :
    allowed i l a = true ↔ i = .fields ∨
    ((l.source ≠ none ∨ a.source ≠ none) ↔ (l.day ≠ none ∨ a.day ≠ none)) := by
  have e (b c : Bool) : (b == c) = true ↔ (b = true ↔ c = true) := by cases b <;> cases c <;> decide
  have v {α : Type} (x : Option α) : x.isSome = true ↔ x ≠ none := by cases x <;> simp
  rw [allowed,Bool.or_eq_true,beq_iff_eq,e]
  simp only [Bool.or_eq_true,v]

theorem fixing_iff (i : Interpretation) (u : Unit) (paid : Nat) (l a : Clause) (k : Fixing) :
    fixing i u paid l a = some k ↔ Consistent i u paid l a k := by
  unfold fixing Consistent
  simp only [← allowed_iff,← resolve_iff]
  cases k with
  | mk z f d =>
    cases allowed i l a <;> cases resolve .official l.source a.source <;>
      cases resolve paid l.day a.day <;> simp [Option.bind,eq_comm]

abbrev Table := Fixing → Option Scale

def quote (i : Interpretation) (u : Unit) (paid n : Nat) (l a : Clause) (table : Table) := do
  let k ← fixing i u paid l a
  let s ← table k
  if s.numerator > 0 then
    let x ← s.exact n
    some (k,s,x)
  else none

def Exchange (i : Interpretation) (u : Unit) (paid n : Nat) (l a : Clause) (table : Table)
    (k : Fixing) (s : Scale) (x : Nat) :=
  Consistent i u paid l a k ∧ table k = some s ∧ 0 < s.numerator ∧
    0 < s.denominator ∧ x*s.denominator = n*s.numerator

theorem quote_iff (i : Interpretation) (u : Unit) (paid n : Nat) (l a : Clause)
    (table : Table) (k : Fixing) (s : Scale) (x : Nat) :
    quote i u paid n l a table = some (k,s,x) ↔ Exchange i u paid n l a table k s x := by
  simp only [Exchange,← fixing_iff,← Scale.exact_iff,quote]
  simp only [bind,Option.bind_eq_some]
  constructor
  · rintro ⟨m,v,t,h,z⟩
    split at z
    · next q =>
      obtain ⟨y,w,e⟩ := Option.bind_eq_some.mp z
      cases e
      exact ⟨v,h,q,w⟩
    · cases z
  · rintro ⟨v,h,q,w⟩
    exact ⟨k,v,s,h,by simp [q,w]⟩

end Currency
end Dogma
