import Dogma.GuaranteeSubjectTests
set_option autoImplicit false
set_option maxHeartbeats 7400000
set_option maxRecDepth 23000
namespace Dogma.Guarantee.Intake
open Obligations.IndependentGuarantee
theorem reviewed (s : Dispatch) (z : Terms Key Person)
    (h : (original s).review=.ok (.independent z)) :
    z.assignment=s.assignment ∧ z.presentation=s.filing := by
  simp [original,bankDoc,Document.review,bind,Except.bind,Option.any,
    Issuer.independentKind,pure,Except.pure,Option.orElse] at h
  repeat' first | contradiction | split at h
  cases h
  exact ⟨rfl,rfl⟩
end Dogma.Guarantee.Intake

namespace Dogma.Guarantee.Assignee
open Guarantee.Call Guarantee.Review Guarantee.Ledger

theorem preserved (c x f e t m l u p z) (h : goods c x f e t m l u=some (p,z)) :
    ∃ d, c.provided=some d ∧ d.assignment=c.clause ∧ d.document.since=x.since ∧ d.document.text=x.base ∧
      d.document.filing=x.terms ∧ Intake.Left d.document (point f.main.sent) ∧
      ∀ y ∈ untilPaid c e, (point d.document.step.atTime).through y.change.edge.stamp=true := by
  obtain ⟨a,_,j,_⟩ := (follows ..).mp h
  obtain ⟨d,r,u,i,w,b,g,_,k⟩ := (authentic_iff ..).mp j
  exact ⟨d,r,u,i,w.trans a.symm,b,g,k⟩

namespace Tests
def allowsCopy := {prescribed with required:=[⟨7,some [.copy]⟩]}
def copy7 :=
  let f := pack 4
  {f with main:={f.main with annexes:=[{act with form:=.copy},explanation]}}
def otherEdition := {case1 with provided:=some (edition bank .withConsent allowsCopy)}
def changed := {control with terms:=allowsCopy}
def submittedAs (d : File) (x : Inquiry) (f : Request) := settle d x f (posted 4) cut

theorem consistent :
    submittedAs case1 control (pack 4)=some (4,0,0,100) ∧
    submittedAs case1 control copy7=none ∧ submittedAs case1 changed copy7=none ∧
    submittedAs otherEdition changed copy7=some (4,0,0,100) ∧
    submittedAs otherEdition control (pack 4)=none ∧
    submittedAs otherEdition changed (pack 4)=none ∧
    ask {case1 with provided:=none} 4 4=none ∧
    ask {case1 with provided:=some (edition bank .prohibited)} 4 4=none ∧
    ask {case1 with provided:=some (edition bank400 .withConsent)} 4 4=none := by
  repeat' first | apply And.intro | rfl

def issueAt (k : Time) :=
  let step := {Sent.send .dispatched 1 with atTime:=k}
  let d : Edition := ⟨⟨bank,prescribed,step,.withConsent,none⟩⟩
  ask {case1 with provided:=some d} 4 4

theorem timeOfRelease :
    issueAt ⟨14,1⟩=some (4,0,0,100) ∧ issueAt ⟨14,2⟩=some (4,0,0,100) ∧
    issueAt ⟨14,3⟩=none ∧ issueAt ⟨15,1⟩=none ∧ issueAt ⟨15,2⟩=none := by
  repeat' first | apply And.intro | rfl

def changedGoods :=
  let a : Asset := .bonds 1
  goods (asGoods a) {changed with base:=(asGoods a).issued}
    {copy7 with subject:=a} (swap a (posted 4)) cut (fun _ => true) .silent false

theorem noSubstitute : changedGoods=none ∧
    after (.bonds 1) 4=some (4,⟨.bonds 1,100,0,0,.adaptation⟩) := by
  repeat' first | apply And.intro | rfl
def reread (d : Edition) :=
  match (Intake.original d.document).review with
  | .ok (.independent terms) =>
      ((Match.step 2).assess terms terms.assignment 1 (Match.history [Match.basis] true) Match.stamp).toOption
  | _ => none

theorem clause :
    reread (edition bank .withConsent)=some .transferred ∧
    reread (edition bank .prohibited)=some .noClause ∧
    ask case1 4 4=some (4,0,0,100) := by
  repeat' first | apply And.intro | rfl

def act10 (x : Inquiry) (day : Nat) :=
  {x with since:=some day,stamps:=[{old with dated:=10},{Unified.eight with dated:=10}]}

def specified (g : Undertaking) (day : Nat) :=
  {case1 with issued:=g,provided:=some (edition g .withConsent prescribed (some day))}

def dated (i k : Nat) := submittedAs (specified bank i) (act10 control k) (pack 4)
def inBonds (i k : Nat) :=
  let a : Asset := .bonds 1
  let g := {bank with object:=a}
  goods (specified g i) (act10 {control with base:=g} k) {pack 4 with subject:=a}
    (swap a (posted 4)) cut (fun _ => true) .silent false

theorem consistentDates :
    dated 10 10=some (4,0,0,100) ∧ dated 11 11=none ∧ dated 11 10=none ∧
    dated 10 11=none ∧ submittedAs case1 (act10 control 10) (pack 4)=none ∧
    inBonds 10 10=some (4,⟨.bonds 1,100,0,0,.adaptation⟩) ∧
    inBonds 11 10=none ∧ inBonds 11 11=none := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Guarantee.Assignee
