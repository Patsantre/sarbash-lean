import Dogma.SuretyLimit



set_option autoImplicit false
namespace Dogma.Personal.Days
open Obligations Obligations.Surety.Deadline

def jan : Date := ⟨2024,1,1,by decide⟩
def feb : Date := ⟨2024,2,29,by decide⟩
def cal (closed : Bool) : PerformanceTerm.Calendar :=
  {closedDays:=if closed then [jan.serial+424] else []}
def endDay (dated closed : Bool) :=
  window (cal closed) jan (if dated then .dated feb else .undeterminedOrOnDemand) .absent
def paper (court : Bool) : Procedure :=
  .ordinary (if court then .court else .informalDemand)


def data (dated closed : Bool) (filed : Nat) (court : Bool) :=
  let w := endDay dated closed
  (w.last-jan.serial,if w.rule == .annual then 1 else 2,
    ((paper court).weight w (jan.serial+filed) (jan.serial+740) == .confirmed).toNat)

theorem offset (dated closed : Bool) :
    let w := endDay dated closed
    w.last = jan.serial+(if dated then 424+closed.toNat else 731) ∧
    w.rule = (if dated then ClockRule.annual else .biennial) := by
  cases dated <;> cases closed <;> exact ⟨rfl,rfl⟩

theorem filed_iff (dated closed court : Bool) (filed : Nat) :
    (paper court).weight (endDay dated closed) (jan.serial+filed) (jan.serial+740) = .confirmed ↔
      court=true ∧ filed ≤ (if dated then 424+closed.toNat else 731) := by
  simp only [Procedure.weight,(offset dated closed).1]
  cases dated <;> cases closed <;> cases court <;>
    simp only [paper,Bool.toNat,if_true,if_false,Bool.false_eq_true] <;>
    split <;> simp_all <;> omega

def inPeriod (dated closed : Bool) (filed : Nat) (court : Bool) :=
  let fromDate := if dated then feb.serial else jan.serial
  decide (fromDate≤jan.serial+filed) &&
    ((paper court).weight (endDay dated closed) (jan.serial+filed) (jan.serial+740) == .confirmed)

theorem interval (dated closed court : Bool) (filed : Nat) :
    inPeriod dated closed filed court=true ↔ court=true ∧
      (if dated then 59 else 0)≤filed ∧ filed≤(if dated then 424+closed.toNat else 731) := by
  have shift : feb.serial=jan.serial+59 := rfl
  simp only [inPeriod,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,filed_iff,shift]
  cases dated <;> cases court <;> simp <;> omega

theorem beforeLeap :
    data true false 0 true=(424,1,1) ∧ inPeriod true false 0 true=false ∧
    inPeriod true false 58 true=false ∧ inPeriod true false 59 true=true ∧
    inPeriod true false 424 true=true ∧ inPeriod true false 425 true=false ∧
    inPeriod true true 425 true=true ∧ inPeriod true true 426 true=false ∧
    inPeriod false true 0 true=true ∧ inPeriod false true 731 false=false := by
  repeat' first | apply And.intro | rfl

theorem first (c : PerformanceTerm.Calendar) (d : Nat) :
    d ≤ c.lastDay d ∧ c.lastDay d ∉ c.closedDays ∧
      ∀ t, d ≤ t → t < c.lastDay d → t ∈ c.closedDays := c.firstOpenAtOrAfter d

theorem leap_day :
    feb.afterYears 1 = (Date.mk 2025 2 28 (by decide)).serial ∧
    data true false 425 true = (424,1,0) ∧ data true true 425 true=(425,1,1) ∧
    data false false 731 true=(731,2,1) ∧ data false false 731 false=(731,2,0) ∧
    data false false 732 true=(731,2,0) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Days
