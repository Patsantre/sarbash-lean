import Dogma.UnauthorizedIssuer




set_option autoImplicit false

namespace Dogma.Guarantee.BankPurport
open Issuance Issuance.Sole




inductive Mark where
  | undertake | noIntent | informationOnly | independentOnly | forFee
  deriving DecidableEq, Repr



structure Finding where
  paper : Certificate.Paper
  about : Person
  event : Moment
  mark : Mark

structure Facts where
  paper : Certificate.Paper
  sent : Intake.Dispatch
  methods : List Certificate.Attestation
  inventory : Evidence
  asOf : Moment
  free : Evidence
  creditor : Evidence
  findings : List Finding



def fileWith (x : Facts) (p : Bool) : File :=
  ⟨x.paper, x.sent, x.methods, x.inventory, x.asOf, x.free == .yes, p, x.creditor⟩

theorem setup_independent (x : Facts) (p q : Bool) :
    setUp (fileWith x p) = setUp (fileWith x q) := rfl

def scope (x : Facts) : Bool :=
  setUp (fileWith x false) && role x.paper.text.issuerKind == .securityRules &&
    accepted (substitute x.paper.text) && x.free == .yes

def InScope (x : Facts) : Prop :=
  Authentic (fileWith x false) ∧ x.paper.text.issuerKind = .other ∧
    Complete x.paper.text ∧ x.free = .yes

theorem scope_iff (x : Facts) : scope x = true ↔ InScope x := by
  simp only [scope, InScope, Bool.and_eq_true, beq_iff_eq, setup_iff,
    (issuer_iff _).2.2, complete_iff, and_assoc]


theorem referral (x : Facts) (h : x.paper.text.issuerKind = .other) :
    x.paper.text.review = .ok (.suretyRules x.paper.text) :=
  direct _ h

theorem referral_iff (x : Facts) (complete : Complete x.paper.text) :
    x.paper.text.review = .ok (.suretyRules x.paper.text) ↔ x.paper.text.issuerKind = .other := by
  refine ⟨fun h => ?_, referral x⟩
  by_cases k : x.paper.text.issuerKind = .other
  · exact k
  · have yes := (byKind _).mpr ⟨k,complete⟩
    simp [accepted,h] at yes

def seen (x : Facts) (m : Mark) : Bool :=
  x.findings.any fun a =>
    a.paper == x.paper && a.about == x.sent.text.parties.guarantor &&
    a.event == Review.point x.sent.step.atTime && a.mark == m

def Seen (x : Facts) (m : Mark) : Prop :=
  ∃ a ∈ x.findings, a.paper = x.paper ∧ a.about = x.sent.text.parties.guarantor ∧
    a.event = Review.point x.sent.step.atTime ∧ a.mark = m

theorem seen_iff (x : Facts) (m : Mark) : seen x m = true ↔ Seen x m := by
  simp only [seen, Seen, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]

def Supports (x : Facts) : Prop := Seen x .undertake ∨ Seen x .independentOnly
def Rebuts (x : Facts) : Prop := Seen x .noIntent ∨ Seen x .informationOnly

inductive Reading where
  | presume | requireEvidence
  deriving DecidableEq, Repr

inductive Conclusion where
  | outside | disputed | rebutted | confirmed | presumed | unresolved
  deriving DecidableEq, Repr



def infer (r : Reading) (x : Facts) : Conclusion :=
  if scope x then
    let yes := seen x .undertake || seen x .independentOnly
    let no := seen x .noIntent || seen x .informationOnly
    if no then (if yes then .disputed else .rebutted)
    else if yes then .confirmed
    else if r = .presume then .presumed else .unresolved
  else .outside

def Explained (r : Reading) (x : Facts) : Conclusion → Prop
  | .outside => ¬ InScope x
  | .disputed => InScope x ∧ Supports x ∧ Rebuts x
  | .rebutted => InScope x ∧ ¬ Supports x ∧ Rebuts x
  | .confirmed => InScope x ∧ Supports x ∧ ¬ Rebuts x
  | .presumed => InScope x ∧ ¬ Supports x ∧ ¬ Rebuts x ∧ r = .presume
  | .unresolved => InScope x ∧ ¬ Supports x ∧ ¬ Rebuts x ∧ r = .requireEvidence

theorem infer_iff (r : Reading) (x : Facts) (c : Conclusion) :
    infer r x = c ↔ Explained r x c := by
  have pos : (seen x .undertake || seen x .independentOnly) = true ↔ Supports x := by
    simp only [Supports, Bool.or_eq_true, seen_iff]
  have neg : (seen x .noIntent || seen x .informationOnly) = true ↔ Rebuts x := by
    simp only [Rebuts, Bool.or_eq_true, seen_iff]
  cases c <;> simp only [infer, Explained, ← scope_iff, ← pos, ← neg] <;>
    cases scope x <;> cases (seen x .undertake || seen x .independentOnly) <;>
    cases (seen x .noIntent || seen x .informationOnly) <;> cases r <;> decide

theorem independent_of_interest (r : Reading) (x : Facts) (i : Evidence) :
    infer r {x with creditor := i} = infer r x := rfl


theorem disagreement_iff (x : Facts) :
    infer .presume x ≠ infer .requireEvidence x ↔
      InScope x ∧ ¬ Supports x ∧ ¬ Rebuts x := by
  simp only [← scope_iff, Supports, Rebuts, ← seen_iff, ← Bool.or_eq_true, infer]
  cases scope x <;> cases (seen x .undertake || seen x .independentOnly) <;>
    cases (seen x .noIntent || seen x .informationOnly) <;> decide



def addFinding (x : Facts) (m : Mark) : Facts :=
  {x with findings :=
    ⟨x.paper,x.sent.text.parties.guarantor,Review.point x.sent.step.atTime,m⟩ :: x.findings}

theorem add_iff (x : Facts) (m k : Mark) :
    Seen (addFinding x m) k ↔ m = k ∨ Seen x k := by
  simp [← seen_iff, addFinding, seen]

theorem rebut (r : Reading) (x : Facts) (m : Mark)
    (before : infer .presume x = .presumed)
    (newFact : m = .noIntent ∨ m = .informationOnly) :
    infer r (addFinding x m) = .rebutted := by
  obtain ⟨a,b,_,_⟩ := (infer_iff ..).mp before
  apply (infer_iff ..).mpr
  refine ⟨a,?_,?_⟩
  · unfold Supports at b ⊢
    rcases newFact with rfl|rfl <;> simpa [add_iff] using b
  · simp only [Rebuts, add_iff]
    exact newFact.elim (fun h => .inl (.inl h)) (fun h => .inr (.inl h))

end Dogma.Guarantee.BankPurport
