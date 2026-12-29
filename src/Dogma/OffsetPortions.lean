import Dogma.OffsetHearingTests
set_option autoImplicit false
namespace Dogma.Offset.Portions

inductive Reading where | capped | exact | entire | partialOpen
  deriving Repr, DecidableEq
inductive Decision where | zero | unspent | tooMuch | undecided | posted (n : Nat)
  deriving Repr, DecidableEq

def decideOn (v : Reading) (a b q : Nat) :=
  let m := min a b
  if m=0 then Decision.unspent
  else if q=0 then .zero
  else if v=.exact ∧ m < q then .tooMuch
  else if v=.partialOpen ∧ q < m then .undecided
  else .posted (if v=.entire then m else min m q)

def Spread (a b q n : Nat) :=
  0<n ∧ n ≤ a ∧ n ≤ b ∧ n ≤ q ∧ (n=a ∨ n=b ∨ n=q)
def Valid (v : Reading) (a b q n : Nat) :=
  match v with
  | .capped => Spread a b q n
  | .exact => 0<n ∧ n=q ∧ q ≤ a ∧ q ≤ b
  | .entire => 0<q ∧ 0<n ∧ n ≤ a ∧ n ≤ b ∧ (n=a ∨ n=b)
  | .partialOpen => 0<n ∧ n ≤ q ∧ n ≤ a ∧ n ≤ b ∧ (n=a ∨ n=b)
theorem posted_iff (v : Reading) (a b q n : Nat) :
    decideOn v a b q = .posted n ↔ Valid v a b q n := by
  cases v <;> simp [decideOn,Valid,Spread] <;> (repeat' split) <;> simp <;> omega

theorem legacy (a b q n : Nat) :
    decideOn .capped a b q=.posted n ↔
    close ⟨b,a,0,0⟩ q = some ⟨b-n,a-n,0,n⟩ := by
  rw [posted_iff,consume_iff]
  simp [Valid,Spread,Consumed]
  constructor
  · intro h; exact ⟨n,by omega⟩
  · rintro ⟨j,h⟩; omega

theorem one (v : Reading) (a b : Nat) :
    0<a → 0<b →
    decideOn v a b (min a b)=.posted (min a b) ∧
    (a-min a b=0 ∨ b-min a b=0) ∧ a-min a b+b=b-min a b+a := by
  intro h k
  rw [posted_iff]
  cases v <;> simp [Valid,Spread] <;> omega

theorem debit (v : Reading) (a b q n : Nat) (applied : decideOn v a b q=.posted n) :
    0<n ∧ n ≤ a ∧ n ≤ b ∧ a-n+n=a ∧ b-n+n=b ∧
    (n ≤ q ∨ v=.entire) := by
  rw [posted_iff] at applied
  cases v <;> simp only [Valid,Spread] at applied <;> simp <;> omega

theorem casesOfAmount :
    decideOn .capped 5 8 3=.posted 3 ∧ decideOn .exact 5 8 3=.posted 3 ∧
    decideOn .entire 5 8 3=.posted 5 ∧ decideOn .partialOpen 5 8 3=.undecided ∧
    decideOn .capped 5 8 6=.posted 5 ∧ decideOn .exact 5 8 6=.tooMuch ∧
    decideOn .capped 5 8 0=.zero ∧ decideOn .entire 5 8 0=.zero ∧
    decideOn .capped 5 8 5=.posted 5 ∧ decideOn .capped 8 5 5=.posted 5 ∧
    decideOn .capped 5 5 5=.posted 5 := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Portions
