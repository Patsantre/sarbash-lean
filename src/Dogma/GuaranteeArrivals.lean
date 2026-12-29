import Dogma.GuaranteePrincipalFile
import Dogma.GuaranteeBundle


set_option autoImplicit false
namespace Dogma.Guarantee.Review.Parcel
open Guarantee.Call (Request Letter Annexure)
open Principal (Received arrival)
structure File where
  g : Undertaking
  terms : Call.Rule
  f : Request
  clause : Option Nat
  calendar : Obligations.PerformanceTerm.Calendar
  closed : Evidence

def arrivedAt (x : File) (t : Moment) (p : Letter) :=
  arrival .actual x.g t x.f.main.demand p

def accepted (x : File) (t : Moment) (p : Letter) :=
  match arrivedAt x t p with
  | .arrived _ => p.accompaniesRequest==some true && !p.annexes.isEmpty
  | _ => false
theorem accepted_iff (x t p) : accepted x t p=true ↔
    (∃ a, Principal.Received .actual x.g t x.f.main.demand p a) ∧
      p.accompaniesRequest=some true ∧ p.annexes≠[] := by
  have u : (p.annexes.isEmpty=false) ↔ p.annexes≠[] := by cases p.annexes <;> simp [List.isEmpty]
  cases e : arrival .actual x.g t x.f.main.demand p <;>
    simp [accepted,e,←Principal.arrival_iff,arrivedAt,u]

def safe (x : File) (t : Moment) (p : Letter) :=
  Principal.chronology t p && match arrivedAt x t p with
    | .arrived _ => p.accompaniesRequest==some false ||
        (p.accompaniesRequest==some true && p.inventoryKnown)
    | .pending => !(point p.sent).through t || p.accompaniesRequest==some false
    | _ => false
def part (x : File) (t : Moment) := x.f.additions.filter (accepted x t)
def date (x : File) (t : Moment) (p : Letter) :=
  match arrivedAt x t p with
  | .arrived a => a
  | _ => t
def leaves (x : File) (t : Moment) :=
  x.f.main.annexes ++ (part x t).bind (·.annexes)
def days (x : File) (t : Moment) := (part x t).map (fun p => (date x t p).day)
theorem attached (x t d) : d ∈ days x t ↔
    ∃ p ∈ x.f.additions, p.accompaniesRequest=some true ∧ p.annexes≠[] ∧
      ∃ a, Principal.Received .actual x.g t x.f.main.demand p a ∧ a.day=d := by
  rw [days,List.mem_map]
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨m,u⟩ := List.mem_filter.mp h
    obtain ⟨⟨a,v⟩,i,j⟩ := (accepted_iff ..).mp u
    exact ⟨p,m,i,j,a,v,by simp [date,arrivedAt,(Principal.arrival_iff ..).mpr v]⟩
  · rintro ⟨p,m,i,j,a,v,rfl⟩
    exact ⟨p,List.mem_filter.mpr ⟨m,(accepted_iff ..).mpr ⟨⟨a,v⟩,i,j⟩⟩,
      by simp [date,arrivedAt,(Principal.arrival_iff ..).mpr v]⟩

def ready (x : File) (t : Moment) (a : Moment) :=
  x.closed==Evidence.yes && x.f.main.inventoryKnown &&
    arrivedAt x t x.f.main==Principal.Status.arrived a &&
    x.f.additions.all (safe x t)
def full (x : File) (t : Moment) := Call.Bundle.covers x.terms.required (leaves x t)
def interval (x : File) (t : Moment) (v : Bundle) (r : Span) :=
  let a := date x t x.f.main
  if ready x t a then
    (origin v a.day (days x t) (!full x t)).bind (window r x.calendar x.clause)
  else none
theorem interval_iff (x t v r w) : interval x t v r=some w ↔
    ready x t (date x t x.f.main)=true ∧
    (v=.received ∨ Call.Bundle.Fits x.terms.required (leaves x t)) ∧
    window r x.calendar x.clause ((days x t).foldr max (date x t x.f.main).day)=some w := by
  have g : full x t=true ↔ Call.Bundle.Fits x.terms.required (leaves x t) := Call.Bundle.covers_iff ..
  cases i : ready x t (date x t x.f.main) <;> cases v <;> cases e : full x t <;>
    simp [interval,i,origin,←g,e]
theorem byReceipt (x t r w) : interval x t .received r=some w ↔
    ready x t (date x t x.f.main)=true ∧
    window r x.calendar x.clause ((days x t).foldr max (date x t x.f.main).day)=some w := by
  simp [interval_iff]
end Dogma.Guarantee.Review.Parcel
