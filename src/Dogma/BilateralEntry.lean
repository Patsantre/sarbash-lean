import Dogma.BilateralTrials

set_option autoImplicit false
namespace Dogma.SingleConform.TwoSides
open Quality




def assessDelivery (o : Order) (start finish : Moment) (w a : Run) :=
  if w.event.act.uid == o.claim.source || a.event.act.uid == o.claim.source then none
  else inspect o.claim (delivery o start finish) w a

def aimAfter (o : Order) (start finish : Moment) (w a : Run) :=
  match assessDelivery o start finish w a with
  | none => none
  | some z => if z.debtor == Evidence.yes && a.event.received then some (doubleAim a) else none

theorem precise (o d f w a) : aimAfter o d f w a = some .yes ↔
    ∃ z, assessDelivery o d f w a = some z ∧
      check .jointly o d a.event = .yes ∧ a.event.received = true ∧
      a.calls = true ∧ a.purpose = .yes := by
  have eq (z) (h : assessDelivery o d f w a = some z) :
      z.debtor = .yes ↔ check .jointly o d a.event = .yes := by
    unfold assessDelivery at h
    split at h
    · contradiction
    rw [((result ..).mp h).2.2.1,which]
    have same (k : check .jointly o d a.event = .yes) : who o.claim a = .yes := by
      simp [who,(direct_iff ..).mpr ((check_yes ..).mp k).1]
    simp [For,delivery]
    constructor
    · rintro ⟨p,q⟩
      simpa [terms,p] using q
    · intro p
      exact ⟨same p,by simp [terms,same p,p]⟩
  unfold aimAfter
  cases h : assessDelivery o d f w a with
  | none => simp
  | some z =>
    cases h1 : a.event.received <;> cases h2 : a.calls <;>
      simp [doubleAim,h1,h2,eq _ h]

namespace Trials
theorem separate :
    aimAfter terms5 Instruction.Tests.first due proper (attempt .unknown) = some .unknown ∧
    aimAfter terms5 Instruction.Tests.first due proper (attempt .yes) = some .yes ∧
    aimAfter terms5 Instruction.Tests.first due proper (attempt .no) = some .no ∧
    aimAfter terms5 Instruction.Tests.first due proper {attempt .yes with paper:=some late} = some .yes ∧
    aimAfter terms5 Instruction.Tests.first due proper {attempt .yes with event:=different.event} = none ∧
    assessDelivery terms5 Instruction.Tests.first due proper {proper with
      event:={proper.event with act:={proper.event.act with uid:=101}}} = none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.SingleConform.TwoSides
