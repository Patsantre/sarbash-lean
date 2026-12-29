import Dogma.CessionBundle
set_option autoImplicit false
namespace Dogma.Cession.Bundle



inductive Condition where
 | unconditional | delaying (happened : Option Moment) | ending (happened : Option Moment)
 deriving DecidableEq, Repr

def met (t : Moment) : Condition → Bool
 | .unconditional => true
 | .delaying o => o.any (·.through t)
 | .ending o => !(o.any (·.through t))

structure Calendar where
  key : Key
  part : Condition
  expiredAt : Option Moment
  deriving Repr, DecidableEq

structure Status where
  due : Bool
  live : Bool
  expired : Bool
  deriving Repr, DecidableEq

def status (r : Right) (c : Calendar) (t : Moment) :=
  if r.b.key = c.key then some (Status.mk (r.terms.due.through t)
    (met t c.part) (c.expiredAt.any (·.through t))) else none

theorem describes (r : Right) (c : Calendar) (t : Moment) (s : Status) :
    status r c t = some s ↔ r.b.key=c.key ∧
      s.due = r.terms.due.through t ∧ s.live = met t c.part ∧
      (s.expired = true ↔ ∃ d, c.expiredAt=some d ∧ d.through t = true) := by
  obtain ⟨d,h,x⟩ := s
  by_cases k : r.b.key=c.key
  · cases e : c.expiredAt <;> cases x <;> simp [status,k,e,Option.any]
    all_goals rw [eq_comm (a:=r.terms.due.through t),eq_comm (a:=met t c.part)]
  · simp [status,k]

theorem unchanged (r : Right) (e : Event) (cut : Moment) (p : Bool) (s : Share)
    (c : Calendar) (t : Moment) (ok : change r e cut p = some s) :
    status s.acquired c t = status r c t := by
  obtain ⟨_,_,_,_,_,_,_,_,z⟩ := (change_iff ..).mp ok
  rw [z.2.1];rfl

def amount (s : Scale) (n : Nat) :=
  if s.numerator ≤ s.denominator then s.exact n else none

theorem amount_iff (s : Scale) (n x : Nat) :
    amount s n = some x ↔ s.numerator ≤ s.denominator ∧ 0 < s.denominator ∧
        x*s.denominator = n*s.numerator := by
  by_cases h : s.numerator ≤ s.denominator <;> simp [amount,h,Scale.exact_iff]

theorem within (s : Scale) (n x : Nat) (h : amount s n = some x) : x ≤ n := by
  obtain ⟨q,p,a⟩ := (amount_iff ..).mp h
  have l : x*s.denominator ≤ n*s.denominator := by rw [a]; exact Nat.mul_le_mul_left n q
  by_cases e : x ≤ n
  · exact e
  · exact False.elim (Nat.not_lt_of_le l (Nat.mul_lt_mul_of_pos_right (Nat.gt_of_not_le e) p))

def moneyBurden (n x extra covered : Nat) := (x,n-x,n+(extra-covered))

theorem expense (n x extra covered : Nat) (h : x ≤ n) :
    let z := moneyBurden n x extra covered
    z.1+z.2.1 = n ∧ (z.2.2 > n ↔ covered < extra) := by
  simp only [moneyBurden]; omega
end Dogma.Cession.Bundle
