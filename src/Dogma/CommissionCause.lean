import Dogma.CommissionJournals




set_option autoImplicit false
namespace Dogma.ByLaw.Failure.Cause
open Assumption.Defence (Time)

def absent (x : File) (s : Time) :=
    x.declared.atTime s=some false ∨ x.intended.atTime s=some false ∨
    x.instruction.atTime s=some false

theorem negative (x s) : neither x s=true ↔ absent x s := by
  simp [neither,absent,List.any_eq_true]

theorem exclusive (x s) (n : absent x s) : ¬Given x s := by
  rintro ⟨a,b,d⟩
  simp [absent,a,b,d] at n

theorem failed (x s) : trigger x s=.decided false s ↔ absent x s := by
  by_cases n : absent x s
  · have u := (negative ..).mpr n
    have g : eligible x s=false := by simp [← Bool.not_eq_true,facts,exclusive _ _ n]
    simp [trigger,g,u,n]
  have u : neither x s=false := by simp [← Bool.not_eq_true,negative,n]
  cases k : eligible x s <;> simp [trigger,u,n,k]

theorem pending (x s) : trigger x s=.pending ↔ ¬Given x s ∧ ¬absent x s := by
  rw [←facts,←negative]
  cases e : eligible x s <;> cases b : neither x s <;> simp [trigger,e,b]

def switch (x : File) (t s : Time) :=
  !t.before x.date && (x.declared.atTime s).isNone && neither x s

theorem alternative (x : File) (t s : Time) : switch x t s=true ↔
    t.before x.date=false ∧ x.declared.atTime s=none ∧
    (x.intended.atTime s=some false ∨ x.instruction.atTime s=some false) := by
  cases h : x.declared.atTime s <;> simp [switch,negative,absent,h,and_assoc]

theorem proves (x t s) (u : switch x t s=true) :
    x.declared.atTime s=none ∧ trigger x s=.decided false s ∧ ¬Change x t s := by
  obtain ⟨_,a,b⟩ := (alternative ..).mp u
  have k : absent x s := .inr b
  exact ⟨a,(failed ..).mpr k,fun g => exclusive x s k g.2⟩

def caseAt (x t s) :=
  if switch x t s then {outgoing x with ground:=.otherLaw 1002 (trigger x s) x.principal}
  else outgoing x

theorem preserved (x t s) :
    (caseAt x t s).debt=(outgoing x).debt ∧ (caseAt x t s).ref=(outgoing x).ref ∧
    (caseAt x t s).journal=(outgoing x).journal ∧ (caseAt x t s).consent=.ordinary := by
  cases h : switch x t s <;> simp [caseAt,h,outgoing]

def inspectAt (x t s) :=
  (calculate (caseAt x t s) x t s).map fun z => (z,conforms x t s z)

theorem usual (x t s) (h : switch x t s=false) :
    inspectAt x t s=inspect x t s := by simp [inspectAt,caseAt,h,inspect,report]

theorem same (x t s z) (h : switch x t s=true) :
    inspectAt x t s=some (z,true) ↔ PairOf (caseAt x t s) x t s z ∧ Stays x z := by
  have n := (proves _ _ _ h).2.2
  rw [←calculated]
  cases r : calculate (caseAt x t s) x t s with
  | none => simp [inspectAt,r]
  | some y =>
    by_cases g : y=z
    · subst y; simp [inspectAt,r,jointly,n]
    simp [inspectAt,r,g]

end Dogma.ByLaw.Failure.Cause
