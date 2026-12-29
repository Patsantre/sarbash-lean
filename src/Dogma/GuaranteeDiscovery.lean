import Dogma.GuaranteeScrutiny
set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Scrutiny
open Maturity (File docket)
structure Span where
  view : Review.Span
  cal : Obligations.PerformanceTerm.Calendar
  clause : Option Nat
  last : Nat
def whyNow (x : File) (r : Reason) (k b : Moment) : Grounded :=
  let g := x.copy.sent.text
  ⟨⟨g.id,x.request.main.demand,g.parties.guarantor,g.parties.named,g.parties.principal⟩,
    issues x,arrives x,k,r,b⟩
def reports (x : File) (r : Reason) (k b : Moment) (v : Span) (statedReason : Reason)
    (m : Letter) :=
  known x && realDeadline (whyNow x r k b) statedReason m v.view v.cal v.clause v.last

theorem reports_iff (x r k b v s m) :
    reports x r k b v s m=true ↔
    known x=true ∧
    (∃ d, Review.window v.view v.cal v.clause (arrives x).day=some d ∧ d.last=b.day) ∧
    b.pos=v.last ∧ real (whyNow x r k b)=true ∧
    notified (whyNow x r k b).who (arrives x) b m=true ∧ k.through m.time=true ∧ s=r := by
  simp only [reports,Bool.and_eq_true,realDeadline_iff]
  rfl

def untreated (x : File) (v : EndView) :=
  let c := cutoff v (Docket.suspension (docket x))
  Docket.pending {docket x with paid:=x.paid.filter (fun e => decide (0<e.what.units))} && Maturity.live x c &&
    x.paid.all (fun e => !Ledger.allowed x.copy.sent.text c e || e.what.units==0)

def found (x : File) (r : Reason) (k b : Moment) (a : Span) (v : EndView) (u : Closure) :=
  let g := whyNow x r k b
  known x && untreated x v && x.start.through b && fitsWindow g a.view a.cal a.clause && b.pos==a.last &&
    atEnd v u g (Docket.suspension (docket x))

theorem found_iff (x r k b a v u) :
    let s := Docket.suspension (docket x)
    found x r k b a v u=true ↔ known x=true ∧ untreated x v=true ∧ x.start.through b=true ∧
    (∃ d, Review.window a.view a.cal a.clause (arrives x).day=some d ∧ d.last=b.day) ∧
    b.pos=a.last ∧ real (whyNow x r k b)=true ∧
    chronology (issues x) (arrives x) s (cutoff v s)=true ∧
    k.through (cutoff v s)=true ∧ (u=.discovered ∨ k.through b=true) := by
  simp [found,lastDay,atEnd_iff,whyNow,and_assoc]

theorem refusedFor (x r k b a v u) (h : found x r k b a v u=true) :
    (reasons x).any (fun rs => decide (r∈rs))=true ∧
    (∃ i ∈ x.signs, Docket.Reasonable (docket x) i) := by
  obtain ⟨z,_,_,_,_,g,p,_⟩ := (found_iff ..).mp h
  have w : why (issues x) r=true := ((Bool.and_eq_true ..).mp g).2
  have y := (chronological ..).mp p
  exact ⟨by simp [reasons,z,Option.any,cause,w],(Docket.justified_iff _).mp y.2.2.1⟩

theorem tooLateToReport (x r k b a s m) (h : b.earlier k=true) :
    reports x r k b a s m=false := by
  have z := tooLate (whyNow x r k b) s m h
  simp [reports,realDeadline,z]
end Dogma.Guarantee.Pause.Scrutiny
