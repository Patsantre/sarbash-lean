import Dogma.BankPurportAmount


set_option autoImplicit false

namespace Dogma.Guarantee.BankPurport.Form
open Obligations.IndependentGuarantee Issuance




def original (m : Medium) (s : Intake.Dispatch) : Document Key Person :=
  let d := Intake.original s
  {d with writing := {d.writing with medium := m}}

theorem price_same (m : Medium) (s : Intake.Dispatch) (t : Moment) (hm : m ≠ .oral) :
    Intake.inspect (original m s) (Intake.chronology s silent t) t =
    Intake.inspect (Intake.original s) (Intake.chronology s silent t) t := by
  cases m
  · contradiction
  · rfl
  · rfl



def refers (x : Facts) := role x.paper.text.issuerKind == .securityRules

theorem refers_iff (x : Facts) : refers x = true ↔ x.paper.text.issuerKind = .other := by
  simp only [refers, beq_iff_eq, (issuer_iff _).2.2]

theorem review_iff (x : Facts) (h : Complete x.paper.text) :
    x.paper.text.review = .ok (.suretyRules x.paper.text) ↔ refers x = true :=
  (referral_iff x h).trans (refers_iff x).symm

def certificate (x : Facts) :=
  Certificate.examine x.paper x.sent.text.parties.guarantor x.methods x.inventory




def matchesIssue (m : Medium) (x : Facts) :=
  certificate x == .accepted && x.paper.earliest == x.sent.since &&
    substitute x.paper.text == original m x.sent &&
    !Intake.Duration.backwards x.paper.text && Intake.left x.sent x.asOf

def MatchesIssue (m : Medium) (x : Facts) : Prop :=
  Certificate.Verified x.paper x.sent.text.parties.guarantor x.methods x.inventory ∧
  x.paper.earliest = x.sent.since ∧ substitute x.paper.text = original m x.sent ∧
  Intake.Duration.backwards x.paper.text = false ∧ Intake.Left x.sent x.asOf

theorem matchesIssue_iff (m : Medium) (x : Facts) :
    matchesIssue m x = true ↔ MatchesIssue m x := by
  simp [matchesIssue, certificate, MatchesIssue, Certificate.verified_iff, Intake.left_iff, and_assoc]

theorem exact_medium {m : Medium} {x : Facts} (a : MatchesIssue m x) :
    x.paper.text.writing.medium = m ∧ m ≠ .oral ∧
    ∃ k ∈ x.methods, k.paper = x.paper ∧ k.author = x.sent.text.parties.guarantor ∧
      Certificate.Fits x.paper x.sent.text.parties.guarantor k := by
  have e : x.paper.text.writing.medium = m :=
    congrArg (fun d => d.writing.medium) a.2.2.1
  obtain ⟨_,h,_,_,_,k,mem,fit⟩ := a.1
  exact ⟨e,e ▸ h,k,mem,fit.1,fit.2.1,fit⟩



def issued (m : Medium) (x : Facts) :=
  matchesIssue m x && refers x && accepted (substitute x.paper.text)

def Issued (m : Medium) (x : Facts) : Prop :=
  MatchesIssue m x ∧ x.paper.text.issuerKind = .other ∧ Complete x.paper.text

theorem issued_iff (m : Medium) (x : Facts) : issued m x = true ↔ Issued m x := by
  simp only [issued, Issued, Bool.and_eq_true, matchesIssue_iff, refers_iff, complete_iff, and_assoc]

theorem issued_review {m : Medium} {x : Facts} (h : Issued m x) :
    x.paper.text.review = .ok (.suretyRules x.paper.text) := referral x h.2.1

def InScope (m : Medium) (x : Facts) : Prop := Issued m x ∧ x.free = .yes

theorem scope_iff (m : Medium) (x : Facts) :
    (issued m x && x.free == .yes) = true ↔ InScope m x := by
  simp [InScope, issued_iff]




def infer (m : Medium) (r : Reading) (x : Facts) : Conclusion :=
  if issued m x && x.free == .yes then
    match seen x .undertake || seen x .independentOnly, seen x .noIntent || seen x .informationOnly with
    | true, true => .disputed
    | false, true => .rebutted
    | true, false => .confirmed
    | false, false => if r = .presume then .presumed else .unresolved
  else .outside

def Grounds (m : Medium) (r : Reading) (x : Facts) : Conclusion → Prop
  | .outside => ¬ InScope m x
  | .disputed => InScope m x ∧ Supports x ∧ Rebuts x
  | .rebutted => InScope m x ∧ ¬ Supports x ∧ Rebuts x
  | .confirmed => InScope m x ∧ Supports x ∧ ¬ Rebuts x
  | .presumed => InScope m x ∧ ¬ Supports x ∧ ¬ Rebuts x ∧ r = .presume
  | .unresolved => InScope m x ∧ ¬ Supports x ∧ ¬ Rebuts x ∧ r = .requireEvidence

theorem infer_iff (m : Medium) (r : Reading) (x : Facts) (c : Conclusion) :
    infer m r x = c ↔ Grounds m r x c := by
  cases c <;> simp only [infer, Grounds, ← scope_iff, Supports, Rebuts, ← seen_iff, ← Bool.or_eq_true] <;>
    cases (issued m x && x.free == .yes) <;> cases (seen x .undertake || seen x .independentOnly) <;>
    cases (seen x .noIntent || seen x .informationOnly) <;> cases r <;> decide

theorem paper_scope (x : Facts) : InScope .paper x ↔ BankPurport.InScope x := by
  unfold InScope Issued
  rw [and_assoc, and_assoc]
  exact Iff.rfl

theorem paper_infer (r : Reading) (x : Facts) : infer .paper r x = BankPurport.infer r x := by
  apply (infer_iff ..).mpr
  have h := (BankPurport.infer_iff r x _).mp rfl
  cases e : BankPurport.infer r x <;> rw [e] at h <;>
    simpa only [Grounds, Explained, paper_scope] using h

theorem interest_independent (m : Medium) (r : Reading) (x : Facts) (i : Evidence) :
    infer m r {x with creditor := i} = infer m r x := rfl

end Dogma.Guarantee.BankPurport.Form
