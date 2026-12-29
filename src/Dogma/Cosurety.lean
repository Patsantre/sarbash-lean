import Dogma.SuretyTotal
set_option autoImplicit false
namespace Dogma.Personal.Team
open Obligations.Surety (Reply)

inductive Band where | simultaneous | secondAfterFirst
  deriving DecidableEq, Repr
def reach (s : Routes.Source) (r : Reply) (v : Band) (firstSeen : Bool) (due cap direct : Nat) :=
  if v=.secondAfterFirst ∧ firstSeen=false then 0
  else Routes.seek s r (.together .uncovered) direct due cap
theorem stages (s : Routes.Source) (r : Reply) (v : Band) (f : Bool) (d c m n : Nat) (h : 0<n) :
    n ≤ reach s r v f d c m ↔
      (v=.simultaneous ∨ f=true) ∧ n≤c ∧ n≤d ∧
        (s=.regular ∨ ((r=.refused ∨ r=.reasonableTimeExpired) ∧ n+m ≤ d)) := by
  cases v <;> cases f <;> simp [reach,Routes.bound _ _ _ _ _ _ _ h] <;> omega

inductive Span where | all | different | same
  deriving DecidableEq, Repr
def forPart (v : Span) (i k : Fin 4) :=
  match v with
  | .all => true
  | .different => i==k
  | .same => k==0

def enabled (v : Span) (is : List (Fin 4)) (k : Fin 4) :=
  is.any fun i => forPart v i k
theorem group (v : Span) (is : List (Fin 4)) (k : Fin 4) :
    enabled v is k=true ↔ ∃ i ∈ is, v=.all ∨ (v=.different ∧ i=k) ∨ (v=.same ∧ k=0) := by
  cases v <;> simp [enabled,forPart,List.any_eq_true]

def segment (v : Span) (is : List (Fin 4)) (due : Fin 4 → Nat) (k : Fin 4) :=
  if enabled v is k then due k else 0

def exposure (v : Span) (is : List (Fin 4)) (due : Fin 4 → Nat) :=
  let n := segment v is due
  n 0 + n 1 + n 2 + n 3

theorem ceiling (v : Span) (is : List (Fin 4)) (due : Fin 4 → Nat) :
    exposure v is due ≤ due 0 + due 1 + due 2 + due 3 := by
  have bound (k : Fin 4) : segment v is due k ≤ due k := by simp [segment];split <;> omega
  have a := bound 0
  have b := bound 1
  have c := bound 2
  have d := bound 3
  simp only [exposure];omega

def quota (x y a b : Nat) :=
  ((throughZero (x+y)).filter fun m => decide (0<a+b ∧ m*(a+b)=(x+y)*a))
theorem quota_iff (x y a b k : Nat) :
    k ∈ quota x y a b ↔ k≤x+y ∧ 0<a+b ∧ k*(a+b)=(x+y)*a := by
  simp [quota,throughZero_iff,List.mem_filter]
theorem fixed {x y a b k l : Nat} (p : k ∈ quota x y a b) (q : l ∈ quota x y a b) : k=l := by
  rw [quota_iff] at p q
  exact Nat.eq_of_mul_eq_mul_right p.2.1 (p.2.2.trans q.2.2.symm)

structure Balance where
  toFirst : Nat
  toSecond : Nat
  deriving DecidableEq, Repr
def settle (joint : Bool) (external x y k received reverse : Nat) : Option Balance :=
  if joint && decide (external=0 ∧ k≤x+y ∧ received≤x-k ∧ reverse≤k-x) then
    some ⟨x-k-received,k-x-reverse⟩
  else none

theorem division (j : Bool) (d x y k p q : Nat) (z : Balance) :
    settle j d x y k p q=some z ↔ j=true ∧ d=0 ∧ k≤x+y ∧
      (z.toFirst+p=x-k ∧ z.toSecond+q=k-x) := by
  obtain ⟨r,s⟩ := z
  cases j <;> simp [settle] <;> omega

theorem noCross {j : Bool} {d x y k p q : Nat} {z : Balance}
    (h : settle j d x y k p q=some z) :
    (z.toFirst+p=0 ∨ z.toSecond+q=0) ∧ x+(z.toSecond+q)=k+(z.toFirst+p) ∧
    y+(z.toFirst+p)=x+y-k+(z.toSecond+q) := by
  rw [division] at h;omega

def possible (x y : Nat) :=
  (throughZero (x+y)).map (fun k => Balance.mk (x-k) (k-x))
theorem spectrum (x y : Nat) (z : Balance) :
    z ∈ possible x y ↔ ∃ k, k ≤ x+y ∧ z.toFirst=x-k ∧ z.toSecond=k-x := by
  cases z; simp [possible,List.mem_map,throughZero_iff]
  constructor <;> rintro ⟨k,h,f,g⟩ <;> exact ⟨k,h,f.symm,g.symm⟩

def sample (last k paid : Nat) :=
  let rem := 20-last
  let u := settle true rem 60 (min last 20) k paid 0
  [if rem=0 then 1 else 0,if u.isSome then 1 else 0,
   (u.map Balance.toFirst).getD 0,(u.map Balance.toSecond).getD 0,rem]

def parties : List (Fin 4) := [0,1,2,3]
def initial (_ : Fin 4) := 25
def afterD (i : Fin 4) := if i=2 then 0 else 25
theorem trials :
    reach .regular .notRequested .simultaneous false 100 100 0=100 ∧
    reach .regular .notRequested .secondAfterFirst false 100 100 0=0 ∧
    reach .regular .notRequested .secondAfterFirst true 100 100 0=100 ∧
    reach .pact .notRequested .secondAfterFirst true 100 100 0=0 ∧
    exposure .different parties initial=100 ∧ exposure .same parties initial=25 ∧
    exposure .different [2] initial=25 ∧ exposure .different [2] afterD=0 ∧
    exposure .all [1,2] initial=100 ∧ exposure .all [2] afterD=75 ∧
    quota 100 0 1 3=[25] ∧ quota 100 0 1 1=[50] ∧ quota 1 0 1 1=[] ∧
    settle true 0 100 0 25 0 0=some ⟨75,0⟩ ∧ settle true 0 100 0 50 0 0=some ⟨50,0⟩ ∧
    settle false 0 100 0 25 0 0=none ∧ sample 20 40 10=[1,1,10,0,0] ∧
    sample 20 65 0=[1,1,0,5,0] ∧ sample 19 40 0=[0,0,0,0,1] := by decide
end Dogma.Personal.Team
