import Dogma.PauseIndexed
import Dogma.GuaranteeDefaultPrice


set_option autoImplicit false
namespace Dogma.Guarantee.Ceiling.Delay.Indexed
open Review (Span Clock)
open Review.Parcel (before date credited linked)
def verified (x : Case) (t : Moment) :=
  active x (Review.point x.request.main.sent) && active x t &&
    Unified.monetary x.d.text.object && three x.d.text.parties &&
    x.d.text.quantity==.fixed x.face && x.noPause==Evidence.yes &&
    x.request.additions.isEmpty && Call.Bundle.known x.request &&
    Review.Numbered.complete (inquiry x) x.request &&
    Trace.ordered (before t x.paid) && decide (credited (record x) t x.paid≤x.request.requested) &&
    (before t x.paid).all (fun e => !Ledger.allowed x.d.text t e ||
      (linked (record x) t e && (date (record x) t x.request.main).earlier e.time &&
       decide (0<e.what.units) && e.uid != x.request.main.demand))

theorem papers (x t) (h : verified x t=true) :
    Review.Numbered.Inspected (inquiry x) x.request .demand ∧
    ∀ a ∈ x.request.main.annexes, a.conforms=some true ∧
      Review.Numbered.Record (inquiry x) .demand x.request a.kind := by
  simp only [verified,Bool.and_eq_true] at h
  exact (Review.Numbered.complete_iff ..).mp h.1.1.1.2

def objective (x : Case) (t : Moment) (v : Span) :=
  if verified x t then
    (Review.Parcel.interval (record x) t .received v).map fun w =>
      (w,x.request.requested,credited (record x) t x.paid)
  else none

theorem basis (x t v w n a) : objective x t v=some (w,n,a) ↔
    verified x t=true ∧ Review.Parcel.interval (record x) t .received v=some w ∧
    x.request.requested=n ∧ credited (record x) t x.paid=a := by
  cases h : verified x t <;> cases e : Review.Parcel.interval (record x) t .received v <;>
    simp [objective,h,e]

theorem unchanged (x : Case) (t v d) :
    objective {x with chosen:=d} t v=objective x t v := rfl

theorem ceiling (x t v w n a) (h : objective x t v=some (w,n,a)) :
    n≤x.face ∧ a≤n ∧ n-a+a=n := by
  obtain ⟨p,_,rfl,rfl⟩ := (basis ..).mp h
  have r : x.request.requested≤x.face := (papers x t p).1.2.2.2.2.2.1
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at p
  have q := p.1.2
  exact ⟨r,q,Nat.sub_add_cancel q⟩

def eligible (x : Case) (t : Moment) := verified x t && x.chosen.positive
def report (x : Case) (t : Moment) (v : Span) (u : Clock) :=
  if eligible x t then Review.Parcel.assess (record x) t x.chosen x.paid .received v u else none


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


theorem alsoDue (x t v u w b n a s) (h : report x t v u=some (w,b,some n,a,s)) :
    objective x t v=some (w,n,a) ∧ x.chosen.positive=true ∧
    Review.Parcel.recognized (record x) t x.chosen=true := by
  obtain ⟨e,i,p,_,_,j,q,r,_⟩ := (claimed ..).mp h
  exact ⟨(basis ..).mpr ⟨((Bool.and_eq_true ..).mp e).1,i,q,r⟩,j,p⟩

theorem delayed (x t v u w b n a) :
    report x t v u=some (w,b,some n,a,.delay) ↔
    objective x t v=some (w,n,a) ∧ x.chosen.positive=true ∧
    Review.Parcel.recognized (record x) t x.chosen=true ∧
    Review.Parcel.consistent (record x) t x.chosen x.paid=true ∧
    decide (x.chosen.made.day≤w.last)=b ∧ u=.common ∧
    Review.Parcel.timePaid (record x) t w x.paid<x.request.requested ∧ w.last<t.day := by
  rw [claimed,Review.Parcel.delay,basis]
  simp only [eligible,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h,p⟩,i,r,c,d,_,e,s,_,a,k,l⟩
    exact ⟨⟨h,i,e,s⟩,p,r,c,d,a,k,l⟩
  · rintro ⟨⟨h,i,e,s⟩,p,r,c,d,a,k,l⟩
    exact ⟨⟨h,p⟩,i,r,c,d,p,e,s,p,a,k,l⟩

def figure (x : Case) (t : Moment) (v : Span) (d : Data) (r : Reach) (b : Blame) := do
  let (w,_,some n,a,s) ← report x t v .common | none
  match s with
  | .delay => some (n-a,account x w t d r b)
  | .paidInTime => some (n-a,some (0,none,some 0))
  | _ => some (n-a,none)

theorem loss (x t v d r b w m n a i k c)
    (h : report x t v .common=some (w,m,some n,a,.delay)) :
    figure x t v d r b=some (n-a,some (i,some k,c)) ↔
      base x w t d=true ∧
      Overdue.Period.bill .quotation (episode x w t d) d.liability d.rates d.scale d.year=some i ∧
      (∃ p, d.proof=some p ∧ Overdue.Period.Damage.proved (episode x w t d) p=true ∧ p.loss.units-i=k) ∧
      Delay.ceiling x r b (i+k)=c := by
  rw [← net]
  simp [figure,h]
end Dogma.Guarantee.Ceiling.Delay.Indexed
