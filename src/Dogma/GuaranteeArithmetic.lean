import Dogma.GuaranteeReach
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Settlement
open Obligations.IndependentGuarantee (Quantity)

def minus (a b : Price) : Price :=
  if a=b ∨ a=.fixed 0 then .fixed 0 else
    match a with
    | .add x y => if y=b then x else if x=b then y else .subtract a b
    | _ => .subtract a b

theorem subValue (g d a b) :
    amount g d (minus a b)=amount g d a-amount g d b := by
  by_cases h : a=b ∨ a=.fixed 0
  · rw [minus,if_pos h]
    rcases h with rfl|rfl <;> simp [amount]
  rw [minus,if_neg h]
  cases a <;> simp only [amount] <;> try rfl
  split
  · next e => simp [e]
  split
  · next e => simp only [e];omega
  rfl

def minusSums (a b : Price) : Price :=
  match a,b with
  | .add x y,.add u v =>
    if x=u then minus y v else if x=v then minus y u
    else if y=u then minus x v else if y=v then minus x u else minus a b
  | _,_ => minus a b

theorem sumValue (g d a b) :
    amount g d (minusSums a b)=amount g d a-amount g d b := by
  cases a <;> cases b <;> simp only [minusSums,subValue]
  repeat' split
  all_goals simp_all only [amount,subValue]
  all_goals omega

def simplify : Price → Price
  | .fixed n => .fixed n
  | .observed k => .observed k
  | .add a b => .add (simplify a) (simplify b)
  | .subtract a b => minusSums (simplify a) (simplify b)
  | .atMost k a => if k=0 then .fixed 0 else .atMost k (simplify a)
  | .fromDay k a b => .fromDay k (simplify a) (simplify b)

theorem preserve (g d q) : amount g d (simplify q)=amount g d q := by
  induction q <;> simp [simplify,amount,sumValue, *]
  split <;> simp_all [amount]



def resolve (f : Feed) (d : Nat) (q : Price) :=
  q.eval f d <|> (simplify q).eval f d

theorem resolve_iff (f d q n) : resolve f d q=some n ↔
    Value f d q n ∨ (¬∃ k, Value f d q k) ∧ Value f d (simplify q) n := by
  simp only [←check_value]
  cases h : q.eval f d <;> simp [resolve,h]

theorem sound {f d q n} (h : resolve f d q=some n) : Determined f d q n := by
  rcases (resolve_iff ..).mp h with a | ⟨_,b⟩
  · exact extendsValue _ _ _ _ a
  intro u
  rw [←preserve]
  exact extendsValue _ _ _ _ b u



def Calculates (f : Feed) (d : Nat) (q : Price) (n : Nat) :=
  Value f d q n ∨ (¬∃ k, Value f d q k) ∧ Value f d (simplify q) n

theorem calculates (f d q n) : resolve f d q=some n ↔ Calculates f d q n := resolve_iff ..

theorem determined (f d q n) (a : Calculates f d q n) : Determined f d q n :=
  sound ((calculates ..).mpr a)

theorem fixedAmount (f d k n) : Calculates f d (.fixed k) n ↔ n=k := by
  simp [Calculates,Value]

theorem retains {f d q n} (h : q.eval f d=some n) : resolve f d q=some n :=
  (resolve_iff ..).mpr (.inl ((check_value ..).mp h))

theorem twoReadings {f d q u v}
    (h : amount (fill f u d) d q ≠ amount (fill f v d) d q) :
    resolve f d q=none := by
  cases x : resolve f d q with
  | none => rfl
  | some n => exact False.elim (h ((sound x u).trans (sound x v).symm))

end Dogma.Guarantee.Settlement
