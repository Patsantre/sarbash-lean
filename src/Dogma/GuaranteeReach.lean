import Dogma.GuaranteeValue
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Settlement
open Obligations.IndependentGuarantee (Quantity)




abbrev Input := Key → Nat
def fill (f : Feed) (u : Input) (d : Nat) (k : Key) := (f k d).getD (u k)

def amount (g : Input) (d : Nat) : Price → Nat
  | .fixed n => n
  | .observed k => g k
  | .add a b => amount g d a + amount g d b
  | .subtract a b => amount g d a - amount g d b
  | .atMost k a => min k (amount g d a)
  | .fromDay t a b => if d<t then amount g d a else amount g d b

def Determined (f : Feed) (d : Nat) (q : Price) (n : Nat) :=
  ∀ u, amount (fill f u d) d q=n

theorem total (g : Input) (d : Nat) (q : Price) :
    q.eval (fun k _ => some (g k)) d=some (amount g d q) := by
  induction q <;> simp [Quantity.eval,amount, *] <;> split <;> simp_all

theorem extendsValue (f d q n) (h : Value f d q n) :
    Determined f d q n := by
  intro u
  induction q generalizing n with
  | fixed k => exact h.symm
  | observed k => simp only [Value] at h; simp [amount,fill,h]
  | add x y hx hy =>
    obtain ⟨a,b,j,k,rfl⟩ := h
    simp only [amount,hx a j,hy b k]
  | subtract x y hx hy =>
    obtain ⟨a,b,j,k,c⟩ := h
    simp only [amount,hx a j,hy b k]
    omega
  | atMost k x hx =>
    obtain ⟨a,b,rfl⟩ := h
    simp only [amount,hx a b]
  | fromDay k x y hx hy =>
    rcases h with ⟨j,g⟩|⟨j,g⟩
    · simp [amount,j,hx _ g]
    · simp [amount, Nat.not_lt.mpr j,hy _ g]

theorem certain {f d q n m} (a : Determined f d q n) (b : Determined f d q m) : n=m :=
  (a (fun _ => 0)).symm.trans (b _)

theorem undecided_iff (f d q) : (¬∃ n, Determined f d q n) ↔
    ∃ u v, amount (fill f u d) d q ≠ amount (fill f v d) d q := by
  constructor
  · intro h
    have a := mt (fun (g : Determined f d q (amount (fill f (fun _ => 0) d) d q)) =>
      Exists.intro _ g) h
    obtain ⟨u,hu⟩ := Classical.not_forall.mp a
    exact ⟨u,_,hu⟩
  rintro ⟨u,v,h⟩ ⟨n,g⟩
  exact h ((g u).trans (g v).symm)

end Dogma.Guarantee.Settlement
