import Dogma.GuaranteePayClock
import Dogma.GuaranteeCeiling
import Dogma.GuaranteeAll
import Dogma.GuaranteeCertificate
import Dogma.GuaranteeCopies


set_option autoImplicit false
namespace Dogma.Guarantee.Ceiling.Delay
open Review (Clock Span Dates)
open Review.Parcel (File Decision)
open Obligations.IndependentGuarantee (LiabilityLimit)
structure Case where
  d : Intake.Dispatch
  face : Nat
  days : Option Nat
  limit : LiabilityLimit
  marks : List Certificate.Attestation
  request : Call.Request
  linked : Key
  stamps : List Review.Appearance
  cal : Obligations.PerformanceTerm.Calendar
  chosen : Review.Parcel.Decision
  paid : Ledger.History
  closed : Evidence
  noPause : Evidence

def paper (x : Case) : Certificate.Paper :=
  ⟨{Intake.original x.d with reviewDays:=x.days, liabilityLimit:=x.limit},x.d.since⟩
def active (x : Case) (t : Moment) :=
  Intake.left x.d t && Certificate.inspect (paper x) x.d.text.parties.guarantor x.marks .yes
    (Intake.chronology x.d silent t) t==some (Intake.Result.nominal x.face)
def inquiry (x : Case) : Review.Inquiry :=
  ⟨x.d.text,x.d.filing,x.linked,x.face,x.stamps,x.d.filing.required.map (·.kind),
    x.d.since,x.d.text.last,Call.Bundle.time x.d.filing x.request⟩
def record (x : Case) : Review.Parcel.File :=
  ⟨x.d.text,(paper x).text.presentation,x.request,(paper x).text.reviewDays,x.cal,x.closed⟩
def eligible (x : Case) (t : Moment) :=
  active x (Review.point x.request.main.sent) && active x t &&
    Unified.monetary x.d.text.object && three x.d.text.parties &&
    x.d.text.quantity==.fixed x.face && x.noPause==Evidence.yes &&
    Review.cleared (inquiry x) x.request .demand &&
    Unified.fullFile (inquiry x) x.request && x.chosen.positive

def report (x : Case) (t : Moment) (v : Span) (u : Clock) :=
  if eligible x t then Review.Parcel.assess (record x) t x.chosen x.paid .received v u else none

theorem same (x t) : active x t=true ↔ Intake.Left x.d t ∧
    Certificate.inspect (paper x) x.d.text.parties.guarantor x.marks .yes
      (Intake.chronology x.d silent t) t=some (.nominal x.face) := by
  simp [active,Intake.left_iff]
theorem claimed (x t v u w b n a s) :
    report x t v u=some (w,b,some n,a,s) ↔
    eligible x t=true ∧ Review.Parcel.interval (record x) t .received v=some w ∧
    Review.Parcel.recognized (record x) t x.chosen=true ∧
    Review.Parcel.consistent (record x) t x.chosen x.paid=true ∧
    decide (x.chosen.made.day≤w.last)=b ∧ x.chosen.positive=true ∧
    x.request.requested=n ∧ Review.Parcel.credited (record x) t x.paid=a ∧
    Review.Parcel.phase (record x) t w x.chosen x.paid u=s := by
  cases i : eligible x t <;> cases y : x.chosen.positive <;>
    simp [report,i,Review.Parcel.result,y,record]

theorem limitOnDebt (x t v u w b n a s) (h : report x t v u=some (w,b,some n,a,s)) :
    n≤x.face ∧ a≤n ∧ n-a+a=n := by
  obtain ⟨e,_,_,c,_,_,r,p,_⟩ := (claimed ..).mp h
  have k := (Review.check_iff ..).mp ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp e).1).1).2
  have d : x.request.requested≤x.face := k.2.2.2.2.1
  have m : Review.Parcel.credited (record x) t x.paid≤x.request.requested := by
    simpa using of_decide_eq_true (((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp c).1).2)
  omega
end Dogma.Guarantee.Ceiling.Delay
