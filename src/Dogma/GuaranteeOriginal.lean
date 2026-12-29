import Dogma.GuaranteeIntake
import Dogma.GuaranteeInspection
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Guarantee.Intake
open Obligations.IndependentGuarantee




structure Dispatch where
  text : Undertaking
  filing : Call.Rule
  step : Commencement.Entry Key Person
  assignment : AssignmentClause


  since : Option Nat

def original (s : Dispatch) : Document Key Person :=
  let g := s.text
  {bankDoc with
    id:=g.id
    writing:=⟨.paper,true,some g.parties.guarantor⟩
    issueDate:=some g.issued.day
    principal:=some g.parties.principal
    beneficiary:=some g.parties.named
    guarantor:=some g.parties.guarantor
    secured:=some g.secured
    subject:=g.object
    quantity:=some g.quantity
    validity:=some {start:=.dispatch,expiry:=.dated g.last}
    callEvent:=some g.trigger
    presentation:=s.filing
    assignment:=s.assignment}

theorem assignmentKept (s : Dispatch) : (original s).assignment=s.assignment := rfl

def chronology (s : Dispatch) (f : Feed) (t : Moment) : Case Key Person :=
  {sentOn:=none, observed:=f,
   issueHistory:=some {entries:=[s.step],completeThrough:=some (.atMoment ⟨t.day,t.pos⟩)}}

def left (s : Dispatch) (t : Moment) :=
  let d := s.step
  let g := s.text
  d.verified && d.document==g.id && d.sender==g.parties.guarantor &&
    (d.recipient==g.parties.named || d.recipient==g.parties.principal) &&
    (d.action==.dispatched || d.action==.handedOver) &&
    g.issued.through (Review.point d.atTime) && (Review.point d.atTime).through t

def Left (s : Dispatch) (t : Moment) :=
  let d := s.step
  let g := s.text
  d.verified=true ∧ d.document=g.id ∧ d.sender=g.parties.guarantor ∧
    (d.recipient=g.parties.named ∨ d.recipient=g.parties.principal) ∧
    (d.action=.dispatched ∨ d.action=.handedOver) ∧
    g.issued.through (Review.point d.atTime)=true ∧ (Review.point d.atTime).through t=true

theorem left_iff (s t) : left s t=true ↔ Left s t := by simp [left,Left,and_assoc]


def checked (s : Dispatch) (g : Undertaking) (p : Call.Rule) (f : Feed) (t : Moment) :=
  if s.text=g ∧ s.filing=p then
    if left s t then some (inspect (original s) (chronology s f t) t)
    else some Result.outside
  else none

theorem exactText (s g p f t n) : checked s g p f t=some (.nominal n) ↔
    s.text=g ∧ s.filing=p ∧ Left s t ∧
    inspect (original s) (chronology s f t) t=.nominal n := by
  by_cases h : s.text=g ∧ s.filing=p
  · simp only [checked,if_pos h,h.1,h.2,←left_iff]
    cases left s t <;> simp
  · rw [checked,if_neg h]
    exact iff_of_false (by intro a;cases a) (fun x => h ⟨x.1,x.2.1⟩)



def openWindow : Option Result → Bool
  | some (.nominal _) | some .unresolved => true
  | _ => false

def applicable (s : Dispatch) (g : Undertaking) (p : Call.Rule) (t : Moment) :=
  openWindow (checked s g p silent t)

theorem effective (s g p t) : applicable s g p t=true ↔
    s.text=g ∧ s.filing=p ∧ Left s t ∧
    openWindow (some (inspect (original s) (chronology s silent t) t))=true := by
  unfold applicable
  by_cases h : s.text=g ∧ s.filing=p
  · simp only [checked,if_pos h,h.1,h.2,←left_iff]
    cases left s t <;> simp [openWindow]
  · simp only [checked,if_neg h,openWindow,Bool.false_eq_true,false_iff]
    exact fun x => h ⟨x.1,x.2.1⟩

end Dogma.Guarantee.Intake
