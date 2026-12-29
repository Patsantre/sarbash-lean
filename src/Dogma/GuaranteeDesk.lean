import Dogma.GuaranteeArrivals
import Dogma.GuaranteeDiscovery
import Dogma.GuaranteeNumbered


set_option autoImplicit false
namespace Dogma.Guarantee.Desk
open Review (point)
open Pause (Reason)
structure Case where
  file : Pause.Maturity.File
  cut : Moment
  closed : Evidence
  calendar : Obligations.PerformanceTerm.Calendar
  span : Review.Span
  close : Nat
  days : Option Nat := none
def paper (x : Case) : Certificate.Paper :=
  let d := Reliance.copy x.file.copy
  {d with text:={d.text with reviewDays:=x.days}}
def doc (x : Case) := x.file.copy.sent.text
def policy (x : Case) := (paper x).text.presentation
def request (x : Case) := x.file.request
def main (x : Case) := (request x).main
def base (x : Case) : Review.Parcel.File :=
  ⟨doc x,policy x,request x,(paper x).text.reviewDays,x.calendar,x.closed⟩
def receipt (x : Case) := Pause.Scrutiny.arrives x.file
def entry (x : Case) :=
  let g := doc x
  let m := main x
  x.file.copy.laterDay.isNone && Intake.left x.file.copy.sent (point m.sent) &&
    Issuance.attested (paper x) g.parties.guarantor x.file.copy.signed .yes &&
    !Intake.Duration.backwards (paper x).text && three g.parties &&
    g.issued.through (point m.sent) && g.quantity==.fixed x.file.face &&
    decide (0<x.file.face) && Unified.monetary g.object &&
    m.guarantee==g.id && m.toParty==g.parties.guarantor &&
    (Review.arrived (request x)).isSome && (point m.sent).through (receipt x) &&
    (receipt x).through x.cut
inductive Task where | compare | examine deriving Repr, DecidableEq
structure Duty where
  bank : Person
  docId : Key
  ref : Key
  since : Moment
  todo : Task
  deriving DecidableEq, Repr
def duty (x : Case) (t : Task) : Duty :=
  ⟨(doc x).parties.guarantor,(doc x).id,(main x).demand,receipt x,t⟩
def queue (x : Case) := if entry x then [duty x .compare,duty x .examine] else []
theorem tasks (x d) : d ∈ queue x ↔ entry x=true ∧ ∃ t, d=duty x t := by
  cases e : entry x
  · simp [queue,e]
  · simp [queue,e]
    constructor
    · rintro (h|h)
      · exact ⟨.compare,h⟩
      · exact ⟨.examine,h⟩
    · rintro ⟨t,rfl⟩
      cases t <;> simp
def following (x : Case) := Review.Parcel.part (base x) x.cut
def extra (x : Case) := match (policy x).supplements with
  | .linked => following x
  | _ => []
def resolved (x : Case) := x.closed==.yes && (main x).inventoryKnown &&
  (request x).additions.all (Review.Parcel.safe (base x) x.cut) &&
  ((policy x).supplements != .unresolved || (following x).isEmpty)
def packets (x : Case) := main x :: extra x
def papers (x : Case) := (packets x).bind (·.annexes)
def combined (x : Case) : Call.Request :=
  {request x with main:={main x with annexes:=papers x},additions:=[]}
theorem linked (x : Case) (h : (policy x).supplements=.linked) :
    papers x=Review.Parcel.leaves (base x) x.cut := by
  simp [papers,packets,extra,h,Review.Parcel.leaves,following,base,main,List.bind]
theorem apart (x : Case) (h : (policy x).supplements=.together) :
    papers x=(main x).annexes := by simp [papers,packets,extra,h,List.bind]
def fit (x : Case) := Call.Bundle.covers (policy x).required (papers x)
theorem complete (x : Case) : fit x=true ↔ Call.Bundle.Fits (policy x).required (papers x) :=
  Call.Bundle.covers_iff _ _
def writtenSet (x : Case) :=
  (main x).fromParty==(doc x).parties.named && Call.written (request x) && fit x
theorem written_iff (x : Case) : writtenSet x=true ↔
    (main x).fromParty=(doc x).parties.named ∧ Call.written (request x)=true ∧
    Call.Bundle.Fits (policy x).required (papers x) := by
  simp [writtenSet,complete,and_assoc]
def matched (x : Case) :=
  let f := combined x
  (main x).fromParty==(doc x).parties.named && x.file.linked==(doc x).secured &&
    f.subject==(doc x).object && Call.written f && f.ground==(doc x).trigger &&
    Call.mentions f && (packets x).all (fun p =>
      (policy x).channels.all (fun cs => decide (p.channel ∈ cs))) &&
    decide (0<f.requested) && decide (f.requested≤x.file.face)
theorem matched_iff (x : Case) : matched x=true ↔
    (main x).fromParty=(doc x).parties.named ∧ x.file.linked=(doc x).secured ∧
    (combined x).subject=(doc x).object ∧ Call.written (combined x)=true ∧
    (combined x).ground=(doc x).trigger ∧ Call.mentions (combined x)=true ∧
    (∀ p ∈ packets x, ∀ cs, (policy x).channels=some cs → p.channel ∈ cs) ∧
    0<(combined x).requested ∧ (combined x).requested≤x.file.face := by
  simp [matched,List.all_eq_true,Option.all,and_assoc]
  cases (policy x).channels <;> simp
end Dogma.Guarantee.Desk
