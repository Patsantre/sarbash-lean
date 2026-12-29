import Dogma.PluralAccount
set_option autoImplicit false
namespace Dogma.Plural.External
open Active





def Respects (x : History) (ws : List Wire) (v : Wire → Bool) :=
  ∀ w∈ws,∀ b, allows x w=some b → v w=b

def value (v : Wire → Bool) : List Wire → Nat
  | [] => 0
  | w::ws => (if v w then w.what.units else 0)+value v ws

def minimum (x : History) (w : Wire) := allows x w==some true

theorem attainable (x ws) : Respects x ws (minimum x) ∧
    value (minimum x) ws=received x ws := by
  constructor
  · intro w _ b y;cases b <;> simp [minimum,y]
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [value,minimum,paid,received,ih]

theorem lower (x ws v) (h : Respects x ws v) : received x ws≤value v ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have l := ih fun u m => h u (.tail _ m)
    by_cases b : allows x w=some true
    · simp [value,received,paid,b,h w (.head _) true b]
      omega
    simp [value,received,paid,b]
    omega


def maximum (x : History) (w : Wire) := allows x w != some false

theorem canMax (x ws) : Respects x ws (maximum x) := by
  intro w _ b h
  cases b <;> simp [maximum,h]

theorem upper (x ws v) (h : Respects x ws v) :
    value v ws≤value (maximum x) ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have l := ih fun u m => h u (.tail _ m)
    by_cases b : allows x w=some false
    · simp [value,maximum,b,h w (.head _) false b] at *
      exact l
    simp only [value]
    have y : maximum x w=true := by simp [maximum,b]
    rw [y,if_pos rfl]
    split <;> omega

theorem fromClear (x n ws) (h : certain x n ws=true) :
    n-value (maximum x) ws=n-received x ws := by
  induction ws generalizing n with
  | nil => rfl
  | cons w ws ih =>
    simp only [certain,Bool.and_eq_true,settled,Bool.or_eq_true,beq_iff_eq] at h
    have v := ih _ h.2
    rcases h.1 with g|g
    · simp [g]
    cases b : allows x w with
    | none => simp [b] at g
    | some y =>
      cases y <;> simp [paid,b] at v <;>
        simp only [value,received,Nat.sub_sub] <;> simp [maximum,paid,b] <;> omega

def bounds (x : History) (d k : Person) : Option (Nat × Nat) :=
  if valid x then (ticks x.c d k).map fun n =>
    (n-value (maximum x) (entries x d k),n-received x (entries x d k))
  else none

theorem range (x d k a b) : bounds x d k=some (a,b) ↔
    Valid x ∧ ∃ n,ticks x.c d k=some n ∧ n-value (maximum x) (entries x d k)=a ∧
      n-received x (entries x d k)=b := by
  simp only [bounds,←checked]
  cases valid x <;> simp [Option.map_eq_some',and_assoc]

theorem inOrder (x d k a b) (e : bounds x d k=some (a,b)) : a≤b := by
  obtain ⟨_,n,_,rfl,rfl⟩ := (range ..).mp e
  have h := lower x (entries x d k) _ (canMax _ _)
  omega

theorem exactRange (x d k z) (h : account x d k=some z) :
    bounds x d k=some (z.balance,z.balance) := by
  obtain ⟨a,_,r,_⟩ := actual _ _ _ _ h
  obtain ⟨b,t,v⟩ := (clear ..).mp a
  exact (range ..).mpr ⟨(checked ..).mp b,_,t,(fromClear _ _ _ v).trans r.symm,r.symm⟩

end Dogma.Plural.External
