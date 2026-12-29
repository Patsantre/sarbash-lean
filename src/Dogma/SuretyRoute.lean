import Dogma.Promise
import Dogma.SecondaryMeans
set_option autoImplicit false
namespace Dogma.Personal.Routes
open Obligations.Surety (Reply DemandFacts Route)
open Secondary.Means (Means Reading access union admissible)
inductive Source where | regular | statute | pact
  deriving Repr, DecidableEq
inductive Check where | firstOnly | together (v : Reading)
  deriving Repr, DecidableEq

def mode : Source → Route
  | .regular => .solidary
  | _ => .subsidiary
def met (s : Source) (r : Reply) :=
  (mode s).ready ⟨r,0,false⟩
def seek (s : Source) (r : Reply) (q : Check) (direct debt limit : Nat) :=
  if met s r then
    match s,q with
    | .regular,_ | _,.firstOnly => min limit debt
    | _,.together v => min limit (access v debt direct)
  else 0
theorem order (s : Source) (r : Reply) :
    met s r=true ↔ s=.regular ∨ r=.refused ∨ r=.reasonableTimeExpired := by
  cases s <;> cases r <;> decide

theorem bound (v : Reading) (s : Source) (r : Reply) (w d c x : Nat) (pos : 0<x) :
    x ≤ seek s r (.together v) w d c ↔ x ≤ c ∧ x ≤ d ∧
    (s=.regular ∨ ((r=.refused ∨ r=.reasonableTimeExpired) ∧
      ((v=.uncovered ∧ x+w ≤ d) ∨ (v=.exhaust ∧ w=0) ∨ (v=.complete ∧ w<d)))) := by
  cases s <;> simp only [seek,order] <;> simp [Nat.le_min,Secondary.Means.size v d w x pos]
  all_goals split <;> simp_all [Nat.le_min,Secondary.Means.size v d w x pos] <;> omega

theorem old_iff (s : Source) (f : DemandFacts) (d c : Nat) :
    min c ((mode s).available f d)=seek s f.reply (.together .uncovered) f.directlyRecoverable d c := by
  cases s <;> cases h : f.reply <;> simp [Route.available,Route.ready,h,mode,seek,met,access]
def possible (s : Source) (r : Reply) (q : Check) (m : Means) (d c : Nat)
    (permitted : Bool) : Option Nat :=
  if !admissible m then none else if !permitted then some 0 else some (seek s r q (union m) d c)
theorem policy (s : Source) (r : Reply) (q : Check) (m : Means) (d c n : Nat)
    (permitted : Bool) (pos : 0<n) :
    possible s r q m d c permitted=some n ↔ admissible m=true ∧
      permitted=true ∧ seek s r q (union m) d c=n := by
  cases h : admissible m <;> cases permitted <;> simp [possible,h,Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)]

structure Position where
  face : Nat
  free : Nat
  deriving Repr, DecidableEq
inductive Step where
  | claimD (n : Nat)
  | claimP (n : Nat)
  | receiptD (n : Nat)
  | receiptP (n : Nat)
  deriving Repr, DecidableEq

def post (z : Position) : Step → Option Position
  | .claimD n => if 0<n ∧ n ≤ z.face then some z else none
  | .claimP n => if 0<n ∧ n ≤ min z.face z.free then some z else none
  | .receiptD n => if 0<n ∧ n ≤ z.face then some {z with face:=z.face-n} else none
  | .receiptP n => if 0<n ∧ n ≤ min z.face z.free then some ⟨z.face-n,z.free-n⟩ else none

def total : Step → Nat
  | .receiptD n | .receiptP n => n
  | _ => 0
def use : Step → Nat
  | .receiptP n => n
  | _ => 0
def run (z : Position) : List Step → Option Position
  | [] => some z
  | e::xs => (post z e).bind (fun w => run w xs)
def sum (f : Step → Nat) : List Step → Nat
  | [] => 0
  | e::xs => f e + sum f xs
theorem step (z w : Position) (e : Step) (h : post z e=some w) :
    w.face+total e=z.face ∧ w.free+use e=z.free := by
  cases e <;> simp [post,total,use] at h ⊢ <;> obtain ⟨m,rfl⟩ := h <;> simp <;> omega
theorem balance (es : List Step) (z w : Position) (h : run z es=some w) :
    w.face+sum total es=z.face ∧ w.free+sum use es=z.free := by
  induction es generalizing z with
  | nil => simp [run] at h;subst z;simp [sum]
  | cons e xs ih =>
    simp only [run,Option.bind_eq_some] at h
    obtain ⟨m,p,q⟩ := h
    have u := ih m q
    have v := step z m e p
    simp only [sum];omega
theorem both (z : Position) (i j : Nat) :
    run z [.claimD i,.claimP j]=some z ↔
      0<i ∧ i≤z.face ∧ 0<j ∧ j≤z.face ∧ j≤z.free := by
  simp only [run,Option.bind_eq_some,Option.some.injEq]; simp [post,Nat.le_min,and_assoc]

theorem trials :
    run ⟨100,40⟩ [.receiptD 30,.claimP 40]=some ⟨70,40⟩ ∧
    run ⟨100,100⟩ [.receiptD 30,.claimD 70,.claimP 70,.receiptP 70]=some ⟨0,30⟩ ∧
    run ⟨100,100⟩ [.receiptD 30,.claimD 70,.claimP 70,.receiptP 70,.receiptD 1]=none ∧
    seek .pact .notRequested .firstOnly 0 70 40=0 ∧
    seek .pact .refused .firstOnly 70 70 40=40 ∧
    possible .pact .refused (.together .uncovered) ⟨70,0,0⟩ 70 40 true=some 0 ∧
    possible .pact .refused (.together .uncovered) ⟨0,70,0⟩ 70 40 true=some 0 ∧
    possible .pact .refused (.together .uncovered) ⟨0,0,0⟩ 70 40 false=some 0 ∧
    possible .statute .pending (.together .uncovered) ⟨0,0,0⟩ 70 40 true=some 0 ∧
    possible .statute .reasonableTimeExpired (.together .uncovered) ⟨0,0,0⟩ 70 40 true=some 40 ∧
    possible .pact .refused (.together .uncovered) ⟨40,30,20⟩ 70 40 true=some 20 := by decide
end Dogma.Personal.Routes
