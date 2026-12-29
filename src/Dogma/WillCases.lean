import Dogma.WillDependence
import Dogma.ConditionCases

set_option autoImplicit false
namespace Dogma.Conditions.Influence
open Trials

def invoice (p : Person) (outside : Nat) (file : Bool) :=
  let unrelated : Item Incident := ⟨2,17,⟨2,1⟩,.external outside⟩
  byInvoice b ⟨1,0⟩ cut (unrelated ::
    if file then [{issued with what:=.invoice p 10 7}] else [])

theorem billing (p outside file) : invoice p outside file=true ↔ file=true ∧ p=20 := by
  have eq : invoice p outside true=true ↔ p=20 := by
    simp [invoice,bill_iff,issued,cut,b,Music.award,← Trace.ordered_iff,
      through,Trace.ordered,Moment.through,Moment.earlier,monetary]
  cases file
  · exact ⟨by intro h; contradiction,fun h => by cases h.1⟩
  · simpa using eq



def lease : Bond := ⟨75,7,1,.agreement,10,20,.doAct,.money 1,20⟩
def outcome (x : Person) (rival : Nat) (submits : Bool) :=
  if submits && decide (rival < 5) then [victory 4 x] else []

def leaving (p : Person) (rival : Nat) (submits : Bool) :=
  competition (leaseFile true false 5) 77 (outcome p rival submits) ⟨7,0⟩

theorem choiceAtFive (rival submits) :
    leaving 10 rival submits=true ↔ submits=true ∧ rival<5 := by
  simp only [leaving,outcome,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rename_i h
    exact ⟨by intro v; contradiction,fun i => False.elim (h i)⟩

def invoiceCheck (p : Person) (e : Evidence) (cs : List Nat) :=
  classify b p e cs (invoice p)
def leaseCheck (p : Person) (e : Evidence) (cs : List Nat) :=
  classify lease p e cs (leaving p)

theorem everyRival (r : Nat) :
    ∃ s ∈ [4,6], ∀ w, leaving 10 r w=leaving 10 s w := by
  by_cases h : r<5
  · refine ⟨4,by simp,fun w => ?_⟩
    simp [leaving,outcome,h]
  · refine ⟨6,by simp,fun w => ?_⟩
    simp [leaving,outcome,h]

theorem everyOutside (r s : Nat) (p : Person) (w : Bool) : invoice p r w=invoice p s w := by
  have eq (x y : Bool) : x=y ↔ (x=true ↔ y=true) := by cases x <;> cases y <;> decide
  exact (eq ..).mpr ((billing ..).trans (billing ..).symm)

def clockOnly (rival : Nat) (_submits : Bool) := decide (rival < 5)

theorem examples :
    invoiceCheck 20 .yes [4,6]=some (.absolute 20) ∧
    invoiceCheck 10 .yes [4,6]=some .outside ∧
    classify b 30 .yes [4,6] (invoice 30)=some .outside ∧
    leaseCheck 10 .yes [4,6]=some (.mixed 10) ∧
    leaseCheck 20 .yes [4,6]=some .outside ∧
    classify lease 10 .unknown [4] (leaving 10)=none ∧
    classify lease 10 .conflict [4,6] (leaving 10)=none ∧
    classify lease 10 .yes [] (leaving 10)=none ∧
    classify lease 10 .yes [4,6] clockOnly=some .outside ∧
    classify lease 10 .yes [6,7] (leaving 10)=some .outside ∧
    classify lease 30 .yes [4,6] (leaving 10)=some .outside ∧
    competition (leaseFile true false 0) 77 (outcome 10 4 true) ⟨7,0⟩=false ∧
    competition (leaseFile true false 5) 77 (outcome 10 4 true) ⟨6,0⟩=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Conditions.Influence
