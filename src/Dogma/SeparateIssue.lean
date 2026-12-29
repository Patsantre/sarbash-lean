import Dogma.SeparateAnswers
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)
open SecondLook (Primary Coherent)

namespace Scope
open Only (Part Rule)




inductive Finding where
  | ordinary (value : Only.Finding)
  | retained
  deriving DecidableEq, Repr

def here (r : Rule) (y : Cell) (p : Part) : Finding :=
  if p.what = .independent then .ordinary .separate
  else if p.fromDebtor ≠ y.history.e.claim.debtor ∨ p.against ≠ y.history.file.creditor then
    .ordinary .wrongParties
  else match y.consequence with
    | .retention => .retained
    | .regular (.due _ _ _ n) =>
      if p.what ≠ .restitution then
        if r = .exclusive then .ordinary .excluded else .ordinary .outside
      else if p.amount = 0 then .ordinary .noAmount
      else if n = 0 then .ordinary .satisfied
      else if p.amount ≤ n then .ordinary (.includePart (n-p.amount))
      else .ordinary (.over n)
    | .regular other => .ordinary (.unresolved other)

def rows (xs : List Cell) (k : EventId) :=
  xs.filter fun y => y.history.e.claim.source == k

def decidePart (r : Rule) (xs : List Cell) (p : Part) :=
  if p.what = .independent then Finding.ordinary .separate
  else match rows xs p.origin with
    | [] => .ordinary .noSource
    | [y] => here r y p
    | _ => .ordinary .ambiguous

theorem local_iff (r y p) :
    (∃ n, here r y p = .ordinary (.includePart n)) ↔
      p.what = .restitution ∧ 0 < p.amount ∧
      p.fromDebtor = y.history.e.claim.debtor ∧ p.against = y.history.file.creditor ∧
      ∃ d c l a, y.consequence = .regular (.due d c l a) ∧ p.amount ≤ a := by
  constructor
  · rintro ⟨n,h⟩
    simp only [here] at h
    repeat' first | contradiction | split at h
    all_goals simp_all
    exact ⟨by omega,_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,by assumption⟩
  · rintro ⟨t,z,a,b,d,c,l,k,g,w⟩
    exact ⟨k-p.amount,by simp [here,g,t,a,b,Nat.ne_of_gt z,
      Nat.ne_of_gt (Nat.lt_of_lt_of_le z w),w]⟩

def Share (q : Question) (s : Packet) (ys : List Rated) (xs : List Cell) (p : Part) :=
  p.what = .restitution ∧ 0 < p.amount ∧
  ∃ y n a, rows xs p.origin = [y] ∧ y.facts.noRetention = true ∧
    Supported y.history q.plan (useRights s q (digest s.asOf ys) y)
      p.fromDebtor p.against n a ∧ p.amount ≤ a

theorem locate (r xs p) :
    (∃ n, decidePart r xs p = .ordinary (.includePart n)) ↔
      ∃ y, rows xs p.origin = [y] ∧ ∃ n, here r y p = .ordinary (.includePart n) := by
  by_cases e : p.what = .independent
  · simp [decidePart,here,e]
  · rw [decidePart,if_neg e]
    cases rows xs p.origin with
    | nil => simp
    | cons a b => cases b <;> simp
end Scope

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
