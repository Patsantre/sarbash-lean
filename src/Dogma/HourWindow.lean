import Dogma.TimeRule




set_option autoImplicit false
namespace Dogma.Timing.Hours

structure Period where
  basis : Basis
  start : Moment
  count : Nat
  deriving DecidableEq, Repr

def minute (x : Moment) := x.day * 1440 + x.pos

def phase (p : Period) (x : Moment) : View :=
  if p.start.pos ≥ 1440 ∨ x.pos ≥ 1440 ∨ p.count = 0 then .wrong
  else if minute x < minute p.start then .before
  else if minute p.start + p.count * 60 < minute x then .past else .now

theorem current (p : Period) (x : Moment) :
    phase p x = .now ↔
      p.start.pos < 1440 ∧ x.pos < 1440 ∧ 0 < p.count ∧
      minute p.start ≤ minute x ∧ minute x ≤ minute p.start + 60 * p.count := by
  simp only [phase]
  repeat' first | split | simp | omega

theorem ordered (x y : Moment) (hx : x.pos < 1440) (hy : y.pos < 1440) :
    minute x ≤ minute y ↔ x.day < y.day ∨ x.day = y.day ∧ x.pos ≤ y.pos := by
  unfold minute
  omega



def tender (p : Period) (v : Standard.Reading) (b : Bond)
    (rules : List Standard.Rule) (e : Quality.Event) :=
  phase p e.act.time == .now && timelyTender v b rules (day e.act.time.day) e

theorem tender_iff (p : Period) (v : Standard.Reading) (b : Bond)
    (rules : List Standard.Rule) (e : Quality.Event) :
    tender p v b rules e = true ↔
    p.start.pos < 1440 ∧ e.act.time.pos < 1440 ∧ 0 < p.count ∧
    minute p.start ≤ minute e.act.time ∧ minute e.act.time ≤ minute p.start + 60 * p.count ∧
    Qualifies b e.act ∧ e.act.what.units = b.units ∧ Standard.Allowed v rules e.place := by
  simp [tender, current, Timing.tender_iff, day, and_assoc]

open Quality

theorem on_clock :
    phase ⟨.contract,⟨3,0⟩,1⟩ ⟨3,1⟩ = .now ∧
    phase ⟨.contract,⟨3,0⟩,1⟩ ⟨3,99⟩ = .past ∧
    phase ⟨.contract,⟨3,1410⟩,1⟩ ⟨3,1409⟩ = .before ∧
    phase ⟨.contract,⟨3,1410⟩,1⟩ ⟨3,1410⟩ = .now ∧
    phase ⟨.contract,⟨3,1410⟩,1⟩ ⟨4,30⟩ = .now ∧
    phase ⟨.contract,⟨3,1410⟩,1⟩ ⟨4,31⟩ = .past ∧
    phase ⟨.contract,⟨3,1410⟩,1⟩ ⟨3,1440⟩ = .wrong ∧
    phase ⟨.contract,⟨3,1440⟩,1⟩ ⟨4,0⟩ = .wrong ∧
    phase ⟨.contract,⟨3,0⟩,0⟩ ⟨3,0⟩ = .wrong := by decide

theorem midnight :
    tender ⟨.contract,⟨4,1410⟩,1⟩ .alternative goods.claim goods.atPlace (truck 30 false) = true ∧
    tender ⟨.contract,⟨4,1410⟩,1⟩ .alternative goods.claim goods.atPlace (truck 31 true) = false ∧
    tender ⟨.contract,⟨4,1410⟩,1⟩ .alternative
      {goods.claim with creditor:=21} goods.atPlace (truck 30 true) = false := by decide
end Dogma.Timing.Hours
