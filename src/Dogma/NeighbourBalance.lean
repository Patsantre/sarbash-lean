import Dogma.InternalBalance
import Dogma.Neighbour
import Dogma.ThroughZero


set_option autoImplicit false
namespace Dogma.Replacement.Benefit
open Foreign (neighbour Gesture garden gesture_iff)

inductive Meaning where | someValue | equivalent
  deriving Repr, DecidableEq

def expects (m : Meaning) (f : Facts) :=
  match m with
  | .someValue => decide (0 < covered f)
  | .equivalent => decide (0 < f.paid ∧ covered f = f.paid)

def agrees (m : Meaning) (f : Facts) :=
  f.t.assistance.all fun a =>
    !neighbour f.t.frame a || a.returnBenefit.allows (expects m f)

def Compatible (m : Meaning) (f : Facts) :=
  ∀ a ∈ f.t.assistance, Gesture f.t.frame a →
    a.returnBenefit.allows (expects m f) = true

theorem agrees_iff (m f) : agrees m f = true ↔ Compatible m f := by
  have implies (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
    cases x <;> cases y <;> decide
  simp only [agrees,Compatible,List.all_eq_true,gesture_iff,implies]

def linked (m : Meaning) (v : Reading) (f : Facts) : Option View :=
  if agrees m f then some (solution v f) else none

theorem right_iff (m v f n) : linked m v f = some (.entitled n) ↔
    Compatible m f ∧ Coherent f ∧ Executed f ∧
    ((v = .quotation ∧ n = f.paid) ∨
     (Uncovered f ∧ Voluntary f ∧
       ((covered f = 0 ∧ n = f.paid) ∨
        (v = .splitAmount ∧ covered f ≠ 0 ∧ n = f.paid-covered f)))) := by
  by_cases h : agrees m f = true <;> simp [linked,← agrees_iff,h,primary]

def possible (m : Meaning) (v : Reading) (f : Facts) :=
  (throughZero f.paid).bind fun b =>
    let g := {f with otherCompensation:=b}
    if consistent g && agrees m g then [(b,solution v g)] else []

theorem possible_iff (m v f b s) :
    (b,s) ∈ possible m v f ↔
    let g := {f with otherCompensation:=b}
    b ≤ f.paid ∧ Coherent g ∧ Compatible m g ∧ s = solution v g := by
  unfold possible
  simp only [Joint.collect,throughZero_iff]
  constructor
  · rintro ⟨n,h,seen⟩
    split at seen
    · next yes =>
      simp at seen
      obtain ⟨rfl,rfl⟩ := seen
      exact ⟨h,(consistent_iff _).mp ((Bool.and_eq_true ..).mp yes).1,
        (agrees_iff ..).mp ((Bool.and_eq_true ..).mp yes).2,rfl⟩
    · contradiction
  · rintro ⟨le,valid,known,rfl⟩
    exact ⟨b,le,by simp [consistent_iff,agrees_iff,valid,known]⟩

def help (e : Evidence) (n : Nat) : Facts :=
  {t:=garden false false e,received:=true,otherCompensation:=n,independentInterest:=true}
theorem neighbourCases :
    linked .someValue .explanation (help .yes 0) = none ∧
    linked .someValue .explanation (help .no 100) = none ∧
    linked .someValue .explanation (help .no 0) = some (.entitled 100) ∧
    linked .someValue .explanation (help .yes 100) = some .noTransfer ∧
    linked .someValue .explanation (help .yes 40) = some .notDetermined ∧
    linked .someValue .splitAmount (help .yes 40) = some (.entitled 60) ∧
    linked .equivalent .splitAmount (help .yes 40) = none ∧
    linked .equivalent .splitAmount (help .no 40) = some (.entitled 60) ∧
    linked .someValue .quotation (help .yes 100) = some (.entitled 100) ∧
    linked .someValue .explanation {help .no 0 with independentInterest:=false} =
      some .notDetermined ∧
    linked .someValue .explanation (help .conflict 0) = none := by decide

theorem unknown :
    (0,.entitled 100) ∈ possible .someValue .splitAmount (help .unknown 0) ∧
    (40,.entitled 60) ∈ possible .someValue .splitAmount (help .unknown 0) ∧
    (100,.noTransfer) ∈ possible .someValue .splitAmount (help .unknown 0) := by
  simp only [possible_iff,← consistent_iff,← agrees_iff]
  decide
end Dogma.Replacement.Benefit
