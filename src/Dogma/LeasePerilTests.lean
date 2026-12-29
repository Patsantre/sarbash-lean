import Dogma.LeasePerilCompare

set_option autoImplicit false
namespace Dogma.Foreign.LeasePeril.Tests
open Actor



def credit (p : Moment) : Input :=
  let t := securedPayment 6
  let r := {t.frame with proposal := {t.frame.proposal with time := p}}
  ⟨9, ⟨{lease with letAt := ⟨5,1⟩},r.principal,r.proposal⟩, {t with frame := r}⟩

def mainCase := credit ⟨6,2⟩

def changeLease (x : Input) (l : Lease) : Input :=
  {x with basis := {x.basis with lease := l}}

def renting (x : Input) (m : Moment) := changeLease x {x.l with letAt := m}



def control (p : Moment) :=
  let x := credit p
  {x with tender := {x.tender with excuseDelay := true}}

def one := control ⟨6,2⟩
def result (x : Input) (c : Cut) := evaluate x c .enforced .listed true true
def yes : Answer := ⟨true,some (30,9),true,true,true⟩
def no : Answer := ⟨false,none,false,false,false⟩
def late : Answer := {no with duty := true}
def three (x : Input) := (result x .byBreach, result x .byRight, result x .byOffer)

theorem baseline :
    mainCase.l.defaultAt = ⟨5,0⟩ ∧ mainCase.l.letAt = ⟨5,1⟩ ∧
    mainCase.l.rightAt = ⟨6,1⟩ ∧ mainCase.r.proposal.time = ⟨6,2⟩ ∧
    mainCase.l.foreclosure = ⟨7,2⟩ ∧
    setup mainCase.l mainCase.r = false ∧
    leased mainCase.l mainCase.r .enforced = false ∧
    prevented mainCase.l mainCase.tender .enforced true true = false ∧
    three mainCase = (late,yes,yes) ∧
    grounds .listed (prior mainCase .enforced) = [.overdue] ∧
    grounds .listed (single mainCase .byRight .enforced) = [.overdue,.loss] ∧
    evaluate mainCase .byRight .rightArises .listed true true = late ∧
    three one = (no,yes,yes) ∧ grounds .listed (single one .byRight .enforced) = [.loss] := by
  repeat' first | apply And.intro | rfl

theorem startEdges :
    three (renting one ⟨1,2⟩) = (no,no,no) ∧
    three (renting one ⟨1,3⟩) = (yes,yes,yes) ∧
    three (renting one ⟨5,0⟩) = (yes,yes,yes) ∧
    three (renting one ⟨5,1⟩) = (no,yes,yes) ∧
    three (renting one ⟨6,1⟩) = (no,yes,yes) ∧
    three (renting one ⟨6,2⟩) = (no,no,yes) ∧
    three (renting one ⟨6,3⟩) = (no,no,no) := by
  repeat' first | apply And.intro | rfl

theorem strictEdges :
    result (renting one ⟨5,0⟩) .beforeBreach = no ∧
    result (renting one ⟨4,9⟩) .beforeBreach = yes ∧
    result one .beforeRight = yes ∧
    result (renting one ⟨6,1⟩) .beforeRight = no ∧
    result (renting one ⟨6,2⟩) .beforeOffer = no ∧
    result (renting (control ⟨6,3⟩) ⟨6,2⟩) .beforeRight = no ∧
    result (renting (control ⟨6,3⟩) ⟨6,2⟩) .beforeOffer = yes ∧
    result (renting one ⟨6,3⟩) .beforeEnforcement = no := by
  repeat' first | apply And.intro | rfl

theorem paymentEdges :
    result (control ⟨6,0⟩) .byRight = no ∧
    result (control ⟨6,1⟩) .byRight = yes ∧
    evaluate (control ⟨6,1⟩) .byRight .rightArises .listed true true = no ∧
    result (control ⟨7,1⟩) .byRight = yes ∧
    result (control ⟨7,2⟩) .byRight = no ∧
    result (control ⟨7,3⟩) .byRight = no ∧
    result (credit ⟨7,2⟩) .byRight = late := by
  repeat' first | apply And.intro | rfl

theorem moveOneEvent :
    three (changeLease one {one.l with defaultAt := ⟨5,1⟩}) = (yes,yes,yes) ∧
    three (changeLease one {one.l with defaultAt := ⟨6,2⟩}) = (no,no,no) ∧
    three (changeLease one {one.l with rightAt := ⟨5,0⟩}) = (no,no,yes) ∧
    three (changeLease one {one.l with rightAt := ⟨6,3⟩}) = (no,no,no) ∧
    three (changeLease one {one.l with foreclosure := ⟨6,2⟩}) = (no,no,no) ∧
    three (changeLease one {one.l with foreclosure := ⟨6,3⟩}) = (no,yes,yes) := by
  repeat' first | apply And.intro | rfl

def swapped := changeLease one {one.l with asset := 8, target := 8}
def otherSource := {one with tender := {one.tender with frame :=
  {one.r with principal := {one.r.principal with source := 99}}}}
def otherUid := {one with tender := {one.tender with frame :=
  {one.r with proposal := {one.r.proposal with uid := 9}}}}



theorem substitutions :
    result one .byRight = yes ∧
    result (changeLease one {one.l with target := 8}) .byRight = no ∧
    result (changeLease one {one.l with asset := 8}) .byRight = no ∧
    live .byRight .enforced swapped.l swapped.r = true ∧
    result swapped .byRight = no ∧
    result (changeLease one {one.l with securedDeal := 18}) .byRight = no ∧
    result (changeLease one {one.l with secured := 8}) .byRight = no ∧
    result (changeLease one {one.l with lessee := 31}) .byRight = no ∧
    result (changeLease one {one.l with consent := true}) .byRight = no ∧
    result otherSource .byRight = no ∧ result otherUid .byRight = no ∧
    result {swapped with tender := single one .byRight .enforced} .byRight = no := by
  repeat' first | apply And.intro | rfl

theorem distinctions :
    evaluate one .byRight .enforced .listed false true = {yes with saved := false} ∧
    evaluate one .byRight .enforced .listed true false = {yes with saved := false} ∧
    result {one with tender := {one.tender with selectPerson := [.law]}} .byRight =
      {yes with duty := false, saved := false} ∧
    result (changeLease mainCase {mainCase.l with target := 8}) .byRight = late ∧
    result (renting mainCase ⟨6,3⟩) .byOffer = late := by
  repeat' first | apply And.intro | rfl


theorem original :
    let x := renting (credit ⟨7,1⟩) ⟨2,2⟩
    x.l = lease ∧ x.tender = securedPayment 7 ∧
    single x .byBreach .enforced = Tenants.withRisk Tenants.payment ∧
    three x = (yes,yes,yes) ∧
    Tenants.protectedLease Tenants.reference (prior x .enforced) .enforced true true = true ∧
    evaluate x .byOffer .rightArises .listed true true = late := by
  intro x
  repeat' first | apply And.intro | rfl



def behind := renting one ⟨5,3⟩
def laterCharge := changeLease behind {behind.l with charged := ⟨5,2⟩}
theorem latePledge :
    result behind .byRight = yes ∧
    linked laterCharge.l laterCharge.r = true ∧
    starts .byRight laterCharge.l laterCharge.r.proposal.time = true ∧
    laterCharge.l.rightAt.through laterCharge.r.proposal.time = true ∧
    laterCharge.r.proposal.time.earlier laterCharge.l.foreclosure = true ∧
    result laterCharge .byRight = no := by
  repeat' first | apply And.intro | rfl

end Dogma.Foreign.LeasePeril.Tests
