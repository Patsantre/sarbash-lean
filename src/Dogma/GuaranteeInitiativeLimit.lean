import Dogma.GuaranteeInitiativeTests
import Dogma.GuaranteeAllKinds



set_option autoImplicit false
namespace Dogma.Guarantee.Main.Initiative.Limit
def page (d : Intake.Dispatch) : Certificate.Paper := ⟨Intake.original d,d.since⟩
def active (d : Intake.Dispatch) (xs : List Certificate.Attestation) (n : Nat) (t : Moment) :=
  Intake.left d t && Certificate.inspect (page d) d.text.parties.guarantor xs .yes
    (Intake.chronology d silent t) t==some (Intake.Result.nominal n)

def within (x : Course) (m : Item Motion) (d : Intake.Dispatch)
    (xs : List Certificate.Attestation) (n : Nat) (c : Key) :=
  start x m && x.g==d.text && x.g.object==Obligations.IndependentGuarantee.Subject.money c &&
  x.g.quantity==Obligations.IndependentGuarantee.Quantity.fixed n &&
  active d xs n x.claim.time && active d xs n x.payment.time && decide (x.payment.what.units≤n)

theorem active_iff (d xs n t) : active d xs n t=true ↔
    Intake.Left d t ∧ Certificate.inspect (page d) d.text.parties.guarantor xs .yes
    (Intake.chronology d silent t) t=some (.nominal n) := by
  simp [active,Intake.left_iff]

theorem covered (x m d xs n c) : within x m d xs n c=true ↔
    start x m=true ∧ x.g=d.text ∧ x.g.object=.money c ∧ x.g.quantity=.fixed n ∧
    active d xs n x.claim.time=true ∧ active d xs n x.payment.time=true ∧ x.payment.what.units≤n := by
  simp [within,and_assoc]

open Trial
def edit (n last : Nat) := {bank with last:=last,quantity:=.fixed n}
def copy (g : Undertaking) : Intake.Dispatch :=
  ⟨g,bankDoc.presentation,Sent.send .dispatched 1,.prohibited,none⟩
def read (x : Course) (m : Item Motion) (g : Undertaking) (n : Nat) :=
  within x m (copy g) [Issuance.sealed (page (copy g))] n 1
def short := {Trial.record with g:=edit 99 20}
def dated (last : Nat) :=
  {Trial.record with
    g:=edit 100 last
    payment:={Trial.record.payment with time:=⟨3,2⟩},
    back:={Trial.record.back with time:=⟨3,3⟩},cut:=⟨3,6⟩}
def next := {motion with time:=⟨3,5⟩}
theorem contrast :
    read Trial.record motion bank 100=true ∧
    start short motion=true ∧ read short motion short.g 99=false ∧
    read short motion bank 100=false ∧
    start (dated 2) next=true ∧ read (dated 2) next (edit 100 2) 100=false ∧
    read (dated 3) next (edit 100 3) 100=true ∧
    within Trial.record motion (copy bank) [Issuance.sealed (page (copy short.g))] 100 1=false ∧
    within Trial.record motion (copy bank) [Issuance.sealed (page (copy bank))] 100 2=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Main.Initiative.Limit
