import Dogma.ConditionalExit
set_option autoImplicit false
namespace Dogma.Conditions
open Unilateral




def evidence (event absence : Bool) :=
  Evidence.meet (if event then .yes else .unknown) (if absence then .no else .unknown)

def repair (x : Evidence) := if x == .conflict then Evidence.unknown else x

theorem impossible (event absence : Bool) :
    evidence event absence = .conflict ↔ event = true ∧ absence = true := by
  cases event <;> cases absence <;> decide

theorem fixed_iff (event absence b : Bool) :
    (repair (evidence event absence)).allows b = true ↔ event = absence ∨ b = event := by
  cases event <;> cases absence <;> cases b <;> decide

def noEvent (a : Use) (endTime t : Moment) (did : Bool) :=
  exitBy a (fun received => endTime.through received && !did) t

def conclude (a : Use) (endTime t : Moment) (e : Evidence) :=
  Evidence.conclude e.options (noEvent a endTime t)

theorem from_facts (a : Use) (endTime t : Moment) (e : Evidence) (b : Bool) :
    (conclude a endTime t e).allows b = true ↔
      ∃ occurred, e.allows occurred = true ∧ noEvent a endTime t occurred = b := by
  simp [conclude,Evidence.conclude_iff,Evidence.option_iff]

namespace Archive
def form (received : Nat) : Use :=
  ⟨⟨⟨7,⟨0,true,true⟩,⟨1,true,true⟩⟩,.leave,[⟨7,0,.leave,.agreement⟩],[],false⟩,
   ⟨1,0⟩,2,if received = 0 then [] else [⟨99,7,⟨received,1⟩,⟨0,1,.leave⟩⟩]⟩

def answer (received cut : Nat) (event absence : Bool) :=
  let e := evidence event absence
  let assess := conclude (form received) ⟨15,0⟩ ⟨cut,0⟩
  (assess e, assess (repair e))

theorem when_iff (received cut : Nat) (event : Bool) :
    noEvent (form received) ⟨15,0⟩ ⟨cut,0⟩ event = true ↔
      15 ≤ received ∧ received + 2 ≤ cut ∧ event = false := by
  have p : PowerAgreement (form received).q := by
    apply (grounds_iff .notAll _ .agreement).mp
    change Unilateral.Ground.agreement ∈ grounds .notAll
      ⟨⟨7,⟨0,true,true⟩,⟨1,true,true⟩⟩,.leave,[⟨7,0,.leave,.agreement⟩],[],false⟩
    decide
  simp only [noEvent,exit_iff,p]
  cases event <;> by_cases h : received = 0 <;>
    simp [form,h,required,matures,Moment.through_iff] <;> omega

theorem visible_iff (received cut : Nat) (event absence b : Bool) :
    (answer received cut event absence).2.allows b = true ↔
      ∃ occurred, (event = absence ∨ occurred = event) ∧
        ((15 ≤ received ∧ received + 2 ≤ cut ∧ occurred = false) ↔ b = true) := by
  have eq (x y : Bool) : x = y ↔ (x = true ↔ y = true) := by cases x <;> cases y <;> decide
  simp only [answer,from_facts,fixed_iff]
  apply exists_congr
  intro x
  exact and_congr_right' ((eq _ _).trans (iff_congr (when_iff received cut x) Iff.rfl))

def render (d cut event absence : Nat) :=
  match answer d cut (event == 1) (absence == 1) with
  | (.conflict,.no) => [9,0]
  | (.conflict,_) => [9,1]
  | (.unknown,_) => [0,1]
  | (.yes,_) => [1]
  | (.no,_) => [0]

theorem boundaries :
    answer 0 22 false true = (.no,.no) ∧ answer 14 22 false true = (.no,.no) ∧
    answer 15 22 false true = (.yes,.yes) ∧ answer 15 22 false false = (.unknown,.unknown) ∧
    answer 15 22 true true = (.conflict,.unknown) ∧
    answer 21 22 true true = (.conflict,.no) ∧ answer 21 23 true true = (.conflict,.unknown) ∧
    answer 21 22 false false = (.no,.no) ∧ answer 21 23 false false = (.unknown,.unknown) := by decide

end Archive
end Dogma.Conditions
