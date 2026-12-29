import Dogma.LiveDuty
import Dogma.PairPublic

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Repeat.Consult
open Life Life.Ledger Mixed Revision Integrated Common



def Explains (x : Option Surety.Position) : Reason → Prop
  | .noDischarge => False
  | .missing => x = none ∨ ∃ p, x = some p ∧ p.cover.value = some true ∧ p.covered = none
  | .unresolved c => ∃ p, x = some p ∧ p.cover = c ∧ p.cover.value = none
  | .excluded c => ∃ p, x = some p ∧ p.cover = c ∧ p.cover.value = some false
  | .exhausted => ∃ p, x = some p ∧ p.cover.value = some true ∧ p.covered = some 0
  | .live n => ∃ p, x = some p ∧ p.cover.value = some true ∧ p.covered = some n ∧ 0 < n

theorem explains_iff (x r) : characterize x = r ↔ Explains x r := by
  cases r with
  | live n => exact positive x n
  | _ =>
    cases x with
    | none => simp [characterize,Explains]
    | some p =>
      cases e : p.cover.value with
      | none => simp [characterize,Explains,e]
      | some b =>
        cases b <;> cases k : p.covered <;> simp [characterize,Explains,e,k]
        all_goals split <;> simp_all

def Why (z : Integrated.Report) (i : EventId) (r : Reason) :=
  ((∀ x, ¬ PaidSelf z i x) ∧ r = .noDischarge) ∨
  ∃ d, PaidSelf z i d ∧ Explains (supportBefore z d) r

theorem why_iff (z i r) : reason z i = r ↔ Why z i r := by
  cases k : discharge z i with
  | none => simp [reason,Why,←discharge_iff,k,eq_comm]
  | some d => simp [reason,Why,←discharge_iff,k,explains_iff]

def Answers (z : Integrated.Report) (i : EventId) (a b : Option Duty) (r : Reason) :=
  (∀ x, a = some x ↔ PaidSelf z i x) ∧
  (∀ x, b = some x ↔ PaidSelf z i x ∧ ProtectedDischarge z x) ∧
  Why z i r

theorem bySome {α : Type} (a b : Option α) :
    a = b ↔ ∀ d, b = some d ↔ a = some d := by
  constructor
  · rintro rfl _; exact Iff.rfl
  intro e
  cases a with
  | some d => exact ((e d).mpr rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some d => exact (e d).mp rfl

theorem answers_iff (z i a b r) :
    (dutyUnder .issued z i,duty z i,reason z i) = (a,b,r) ↔ Answers z i a b r := by
  simp only [Prod.mk.injEq,Answers,dutyUnder]
  rw [bySome (discharge z i) a,bySome (duty z i) b]
  simp only [why_iff,discharge_iff,duty_iff,Required]

theorem obligation (i v n a b r) :
    Public.obligation i v n = .ok (a,b,r) ↔
    ∃ z, Integrated.Recorded i z ∧ z.passes v = true ∧ Answers z n a b r := by
  simp only [Public.obligation,Public.prior,←and_assoc,←Integrated.graph,←answers_iff]
  cases Integrated.evaluate i v <;> simp [Except.map]

theorem invalid (i v n u) :
    Public.obligation i v n = .error u ↔ Integrated.evaluate i v = .error u := by
  simp only [Public.obligation,Public.prior]
  cases Integrated.evaluate i v <;> simp [Except.map]

theorem neverBackwards {i v n b r}
    (h : Public.obligation i v n = .ok (none,b,r)) :
    b = none ∧ r = .noDischarge := by
  obtain ⟨z,_,_,a,y,c⟩ := (obligation ..).mp h
  have no (x) : ¬PaidSelf z n x := fun h => by cases (a x).mpr h
  refine ⟨?_,c.resolve_right (fun ⟨x,k,_⟩ => no x k) |>.2⟩
  cases b with
  | none => rfl
  | some d => exact False.elim (no d ((y d).mp rfl).1)

end Dogma.Repeat.Consult
