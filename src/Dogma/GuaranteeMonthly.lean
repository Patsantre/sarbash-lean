import Dogma.GuaranteeOwnFacts
import Dogma.Performance



set_option autoImplicit false
namespace Dogma.Guarantee.Autonomy.Monthly
open Pleas
def fee (g : Parties) (month : Key) : Bond :=
  ⟨month,8,5,.agreement,g.principal,g.guarantor,.doAct,.money 1,10⟩
def plans (g : Parties) : Bond :=
  ⟨6,7,11,.agreement,g.named,g.principal,.doAct,.thing 91,1⟩
def owedBy (g : Parties) (t : Moment) (xs : List (Item Delivery)) :=
  (10 - volume (fee g 1) t xs) + (10 - volume (fee g 2) t xs)

theorem internal (g m) (h : three g=true) :
    (fee g m).debtor=g.principal ∧ (fee g m).creditor=g.guarantor ∧
      (fee g m).debtor≠g.named ∧ (fee g m).creditor≠g.named := by
  simp [three] at h
  simp [fee,h.1.1,h.2]

def absent (b : Bond) (byDay cut : Moment) (xs : List (Item Delivery)) :=
  if byDay.through cut then
    (if volume b byDay xs<b.units then Evidence.yes else .no)
  else if volume b cut xs<b.units then .unknown else .no

theorem absent_iff (b due t xs) :
    absent b due t xs=.yes ↔ due.through t=true ∧
      ∃ n, Received b due xs n ∧ n<b.units := by
  cases r : due.through t <;> simp [absent,r,←received_iff] <;> split <;> simp_all

def submitted (g : Parties) (due cut : Moment) (xs : List (Item Delivery)) : List Plea :=
  [⟨11,.main,7,absent (plans g) due cut xs,true⟩,
   ⟨12,.internal,8,absent (fee g 2) due cut xs,false⟩]

def decision (g : Parties) (d : Certificate.Paper) (marks : List Certificate.Attestation)
    (due cut : Moment) (xs : List (Item Delivery)) := do
  if three g && d.text.principal==some g.principal && d.text.beneficiary==some g.named &&
      d.text.guarantor==some g.guarantor && d.text.id==5 && d.text.secured==some 11 &&
      Trace.ordered xs then
    let a ← Scope.inspect d (submitted g due cut xs) g.guarantor marks .yes Intake.sent cut
    some (owedBy g cut xs,a)
  else none

theorem parties (g d marks due t xs z) : decision g d marks due t xs=some z ↔
    three g=true ∧ d.text.principal=some g.principal ∧ d.text.beneficiary=some g.named ∧
    d.text.guarantor=some g.guarantor ∧ d.text.id=5 ∧ d.text.secured=some 11 ∧
    Trace.Admissible xs ∧ z.1=owedBy g t xs ∧
    Scope.inspect d (submitted g due t xs) g.guarantor marks .yes Intake.sent t=some z.2 := by
  cases z
  unfold decision
  split
  · next h =>
    simp [and_assoc,Trace.ordered_iff] at h
    cases Scope.inspect d (submitted g due t xs) g.guarantor marks .yes Intake.sent t <;>
      simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,eq_comm]
  · next h => simp [Trace.ordered_iff,and_assoc] at h; simp; exact fun a b c f i s o => (h a b c f i s o).elim

end Dogma.Guarantee.Autonomy.Monthly
