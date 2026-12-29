import Dogma.PluralBounds


set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Plural.External.Portion
open Active

abbrev Pick := Wire → Bool
def units (v : Pick) (w : Wire) : Nat := if v w then w.what.units else 0

def amount (f v : Pick) : Nat → List Wire → Nat
  | _,[] => 0
  | n,w::ws =>
    let y := units v w
    (if f w then min n y else 0)+amount f v (n-y) ws

theorem zero (f v ws) : amount f v 0 ws=0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [amount,ih]

theorem bound (f v n ws) : amount f v n ws≤n ∧ amount f v n ws≤value v ws := by
  induction ws generalizing n with
  | nil => simp [amount]
  | cons w ws ih =>
    have y := ih (n-units v w)
    simp only [amount,value,units] at y ⊢
    cases t : f w <;> cases a : v w <;> simp only [t,a,Bool.false_eq_true,if_false,if_true] at y ⊢ <;> omega

def Favour (f : Pick) (ws : List Wire) (v u : Pick) :=
  ∀ w∈ws,if f w then units v w≤units u w else units u w≤units v w



theorem comparison (f ws v u) (g : Favour f ws v u) (n m : Nat) :
    amount f v n ws ≤ amount f u m ws+(n-m) := by
  induction ws generalizing n m with
  | nil => simp [amount]
  | cons w ws ih =>
    have h := g w (.head _)
    have k := ih (fun a e => g a (.tail _ e)) (n-units v w) (m-units u w)
    cases q : f w <;> simp only [amount,q,if_true,if_false,Bool.false_eq_true] at h ⊢ <;> omega

def extreme (x : History) (f : Pick) (best : Bool) (w : Wire) :=
  (allows x w).getD (f w==best)

theorem compatible (x f b ws) : Respects x ws (extreme x f b) := by
  intro w _ r e
  simp [extreme,e]

theorem bracket (x f ws v n) (h : Respects x ws v) :
    amount f (extreme x f false) n ws ≤ amount f v n ws ∧
    amount f v n ws ≤ amount f (extreme x f true) n ws := by
  have e : Favour f ws (extreme x f false) v ∧ Favour f ws v (extreme x f true) := by
    constructor <;> intro w m <;> cases a : allows x w with
    | none => cases t : f w <;> cases y : v w <;> simp [units,extreme,a,t,y]
    | some b => simp [units,extreme,a,h w m b a]
  simpa using And.intro (comparison _ _ _ _ e.1 n n) (comparison _ _ _ _ e.2 n n)

def fixed (x : History) (f : Pick) (n : Nat) (ws : List Wire) : Option Nat :=
  let a := amount f (extreme x f false) n ws
  let b := amount f (extreme x f true) n ws
  if a=b then some a else none

theorem invariant (x f n ws a) : fixed x f n ws=some a ↔
    ∀ v,Respects x ws v → amount f v n ws=a := by
  constructor
  · intro r v h
    have s := bracket x f ws v n h
    simp only [fixed] at r
    split at r
    · simp at r
      omega
    contradiction
  · intro h
    simp [fixed,h _ (compatible x f false ws),h _ (compatible x f true ws)]

end Dogma.Plural.External.Portion
