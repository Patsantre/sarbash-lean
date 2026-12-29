import Dogma.InterestPublication
import Dogma.DefaultGround



set_option autoImplicit false
namespace Dogma.Overdue.Period
open GroundProof (Finding)
open PublicationFile (Papers)
open Interest (Schedule InterestDue One)
structure Case where
  book : Book
  fact : Finding
  start : Moment
  throughDay : Nat
  asOf : Moment
  deriving Repr, DecidableEq

def ready (c : Case) :=
  GroundProof.check c.book c.fact c.asOf &&
  begins .presumed c.book.reason==some c.start.day &&
  (GroundProof.onset c.book c.fact).any (·.through c.start) &&
  c.start.through c.fact.dated &&
  decide (c.start.day≤c.throughDay ∧ c.throughDay≤c.asOf.day ∧ c.throughDay≤c.book.complete) &&
  Trace.ordered c.book.payments && decide (0<Overlap.atStart c.book c.start)

theorem valid (c) : ready c=true ↔
    GroundProof.Addressed c.book c.fact c.asOf ∧ begins .presumed c.book.reason=some c.start.day ∧
    (∃ t, GroundProof.onset c.book c.fact=some t ∧ t.through c.start=true) ∧
    c.start.through c.fact.dated=true ∧ c.start.day≤c.throughDay ∧ c.throughDay≤c.asOf.day ∧
    c.throughDay≤c.book.complete ∧ Trace.Admissible c.book.payments ∧
    volume c.book.reason.debt c.start c.book.payments<c.book.reason.debt.units := by
  have a (x : Option Moment) : x.any (·.through c.start)=true ↔
      ∃ t, x=some t ∧ t.through c.start=true := by cases x <;> simp [Option.any]
  have pos (x y : Nat) : 0<x-y ↔ y<x := by omega
  simp only [ready,a,GroundProof.address,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,
    Trace.ordered_iff,Overlap.atStart,pos,and_assoc]

def principal (v : Injury.Reading) (c : Case) (responsible : Nat → Evidence) : Schedule :=
  fun d => (capital v c.book responsible d).map fun x =>
    if d=c.start.day then min x (Overlap.atStart c.book c.start) else x

theorem balance (v c u d n) (p : 0<n) :
    principal v c u d=some n ↔
    ∃ x, 0<x ∧ (∃ start, begins .presumed c.book.reason=some start ∧
      Trace.Admissible c.book.payments ∧ d≤c.book.complete ∧ start≤d ∧
      shortened v c.book.limit d=false ∧ u d=.yes ∧
      ∃ paid, Received c.book.reason.debt ⟨d,0⟩ (firstDay c.book d) paid ∧
        c.book.reason.debt.units-paid=x) ∧
    (if d=c.start.day then min x (Overlap.atStart c.book c.start) else x)=n := by
  rw [principal,Option.map_eq_some']
  constructor
  · rintro ⟨x,h,e⟩
    have k : 0<x := by split at e <;> omega
    exact ⟨x,k,(applies _ _ _ _ _ k).mp h,e⟩
  rintro ⟨x,k,h,e⟩
  exact ⟨x,(applies _ _ _ _ _ k).mpr h,e⟩

def count (c : Case) := c.throughDay+1-c.start.day
def bill (v) (c : Case) (responsible : Nat → Evidence) (f : Papers)
    (days : Nat) (year : Nat → Nat) :=
  if ready c then price (principal v c responsible)
    (PublicationFile.rate c.book.reason.debt c.asOf f) c.start.day (count c) days year
  else none

theorem calculated (v c u f y w n) :
    bill v c u f y w=some n ↔ ready c=true ∧
    ∃ k, InterestDue (principal v c u)
     (scale y w (PublicationFile.rate c.book.reason.debt c.asOf f)) c.start.day (count c) k ∧
     0<10000*y ∧ n*(10000*y)≤k+10000*y/2 ∧ k+10000*y/2<(n+1)*(10000*y) := by
  rw [bill,Defects.if_result,computed]

theorem inside (p r i n k) (h : InterestDue p r i n k) (d : Nat)
    (x : i≤d) (z : d<i+n) : ∃ m, One p r d m := by
  induction h with
  | empty => omega
  | @next i n v _ first _ ih =>
    by_cases a : i=d
    · exact ⟨v,a ▸ first⟩
    exact ih (by omega) (by omega)

theorem priced (v c u f y w n) (h : bill v c u f y w=some n)
    (d x) (a : c.start.day≤d) (b : d≤c.throughDay)
    (q : principal v c u d=some x) (pos : 0<x) :
    ∃ m, PublicationFile.rate c.book.reason.debt c.asOf f d=some m ∧
      0<w d ∧ y%w d=0 ∧
      (PublicationFile.Statement c.book.reason.debt c.asOf f d m ∨
        ∃ t, f.rates.special=some t ∧ t.debt=c.book.reason.debt ∧ t.source≠.act ∧
          t.first≤d ∧ d≤t.last ∧ t.known≤c.asOf.day ∧ d≤c.asOf.day ∧
          t.justified=.yes ∧ t.rate=m) := by
  obtain ⟨_,k,j,_⟩ := (calculated ..).mp h
  obtain ⟨_,today⟩ := inside _ _ _ _ _ j d a (by unfold count; omega)
  rcases today with ⟨l,_⟩|⟨_,_,_,_,r,_⟩
  · rw [q] at l
    cases l
    omega
  unfold scale at r
  split at r
  · next ok =>
    obtain ⟨m,p,_⟩ := Option.map_eq_some'.mp r
    refine ⟨m,p,ok.2.1,ok.2.2,?_⟩
    by_cases e : PublicationFile.Statement c.book.reason.debt c.asOf f d m
    · exact Or.inl e
    exact Or.inr (PublicationFile.missing _ _ _ _ _ p e)
  · contradiction
end Dogma.Overdue.Period
