import Dogma.JoinedCase



set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Dogma.Public.Casebook.Inquiry
open Joined Joined.Payments

inductive Field where
  | setoff | debt | cover | protectedClaim | protectedAll | collectClaim | collectAll
  deriving DecidableEq, Repr

def value (a : Amounts) : Field → Option Nat
  | .setoff => some a.setoff
  | .debt => some a.unpaid
  | .cover => a.remainingCover
  | .protectedClaim => some a.protectedByClaim
  | .protectedAll => some a.protectedInFull
  | .collectClaim => a.collectibleByClaim
  | .collectAll => a.collectibleInFull

abbrev Demand := Field × Option Nat

def test (qs : List Demand) (z : Line) :=
  qs.all fun d => decide (value (amounts z) d.1=d.2)

def Meets (qs : List Demand) (z : Line) : Prop :=
  ∀ d ∈ qs, value (amounts z) d.1=d.2

theorem test_iff (qs z) : test qs z=true ↔ Meets qs z := by
  simp only [test,List.all_eq_true,decide_eq_true_eq,Meets]

def witnesses (f : File) (qs : List Demand) (b : Bool) :=
  (Casebook.evaluate (.payments f)).rows.filter fun z => test qs z == b

def Fits (f : File) (qs : List Demand) (b : Bool) : Prop :=
  ∃ z, Backstop.Supported f.events f.defences z ∧ (Meets qs z ↔ b=true)

theorem witness_iff (f qs b z) :
    z ∈ witnesses f qs b ↔ Backstop.Supported f.events f.defences z ∧
      (Meets qs z ↔ b=true) := by
  change z ∈ (read f).rows.filter (fun z => test qs z == b) ↔ _
  rw [List.mem_filter,Casebook.exact,beq_iff_eq,←test_iff]
  cases test qs z <;> cases b <;> simp

theorem found (f qs b) : (witnesses f qs b).isEmpty=false ↔ Fits f qs b := by
  unfold Fits
  simp only [←witness_iff]
  cases witnesses f qs b with
  | nil => simp [List.isEmpty]
  | cons x xs => exact ⟨fun _ => ⟨x,List.mem_cons_self ..⟩,fun _ => rfl⟩

inductive Status where
  | noHistory | impossible | possible | necessary
  deriving Repr, DecidableEq

def mark : Bool → Bool → Status
  | false,false => .noHistory
  | false,true => .impossible
  | true,true => .possible
  | true,false => .necessary

def status (f : File) (qs : List Demand) :=
  mark (!(witnesses f qs true).isEmpty) (!(witnesses f qs false).isEmpty)

def Character (f : File) (qs : List Demand) : Status → Prop
  | .noHistory => ¬ Fits f qs true ∧ ¬ Fits f qs false
  | .impossible => ¬ Fits f qs true ∧ Fits f qs false
  | .possible => Fits f qs true ∧ Fits f qs false
  | .necessary => Fits f qs true ∧ ¬ Fits f qs false

theorem status_iff (f qs s) : status f qs=s ↔ Character f qs s := by
  cases s <;> simp only [status,Character,←found] <;>
    cases (witnesses f qs true).isEmpty <;> cases (witnesses f qs false).isEmpty <;> decide

theorem noHistory (f qs) :
    status f qs=.noHistory ↔ (Casebook.evaluate (.payments f)).old.refusal≠none := by
  change status f qs=.noHistory ↔ (read f).old.refusal≠none
  rw [status_iff,Character,←(refusal f).2.1]
  constructor
  · rintro ⟨no,opp⟩
    cases h : (read f).rows with
    | nil => rfl
    | cons z zs =>
      have ok := (Casebook.exact f z).mp (by rw [h];exact List.mem_cons_self ..)
      cases t : test qs z with
      | false => exact False.elim (opp ⟨z,ok,by rw [←test_iff,t]⟩)
      | true => exact False.elim (no ⟨z,ok,by rw [←test_iff,t]⟩)
  · intro e
    have fail : ∀ b, ¬Fits f qs b := by
      rintro b ⟨z,h,_⟩
      have w := (Casebook.exact ..).mpr h
      rw [e] at w
      contradiction
    exact ⟨fail true,fail false⟩

theorem needed (f qs) : status f qs=.necessary ↔
    (∃ z, Backstop.Supported f.events f.defences z) ∧
    ∀ z, Backstop.Supported f.events f.defences z → Meets qs z := by
  rw [status_iff,Character]
  constructor
  · rintro ⟨⟨z,h,_⟩,no⟩
    refine ⟨⟨z,h⟩,fun w m => ?_⟩
    by_cases a : Meets qs w
    · exact a
    · exact False.elim (no ⟨w,m,by simp [a]⟩)
  · rintro ⟨⟨z,h⟩,all⟩
    refine ⟨⟨z,h,by simp [all z h]⟩,?_⟩
    rintro ⟨w,m,n⟩
    have e := n.mp (all w m)
    contradiction

theorem subset {qs rs : List Demand} (sub : ∀ d∈qs, d∈rs) (z : Line) (ok : Meets rs z) :
    Meets qs z := fun d a => ok d (sub d a)

theorem oneLine {f qs z w}
    (yes : z ∈ witnesses f qs true) (no : w ∈ witnesses f qs false) : z.plan ≠ w.plan := by
  obtain ⟨a,x⟩ := (witness_iff ..).mp yes
  obtain ⟨b,y⟩ := (witness_iff ..).mp no
  intro p
  have e := same f z w ((Casebook.exact ..).mpr a) ((Casebook.exact ..).mpr b) p
  subst w
  have bad := y.mp (x.mpr rfl)
  contradiction
end Dogma.Public.Casebook.Inquiry
