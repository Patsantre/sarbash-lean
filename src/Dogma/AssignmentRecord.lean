import Dogma.AssignmentBoundProof



set_option autoImplicit false
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound.Record
open Cession

structure Register where
  title : Bond
  asOf : Moment
  known : Moment
  subsisted : Evidence
  deriving Repr, DecidableEq

def last (x : Docket) := knownBy x.f.price
def checked (x : Docket) (d : Receipt) :=
  x.view==.realBefore && x.f.recordedBirth.isNone && d.title==x.f.price.initial.b &&
  x.f.price.wire==some d.wire && authentic x.f.price && d.allocated==.yes &&
  d.wire.time.through d.seen && d.seen.through x.known && d.wire.time.through x.instant

def Dated (x : Docket) (d : Receipt) :=
  x.view=.realBefore ∧ x.f.recordedBirth=none ∧ d.title=x.f.price.initial.b ∧
  x.f.price.wire=some d.wire ∧ Wire x.f.price ∧ d.allocated=.yes ∧
  d.wire.time.through d.seen=true ∧ d.seen.through x.known=true ∧
  d.wire.time.through x.instant=true

theorem dated (x d) : checked x d=true ↔ Dated x d := by
  simp [checked,Dated,wire_iff,and_assoc]
  cases x.f.recordedBirth <;> simp [Option.isNone]

theorem cut (x d) (h : Dated x d) : (last x).through x.instant=true :=
  le _ _ _ ((Triangle.known x.f.price).2.2 d.wire h.2.2.2.1) h.2.2.2.2.2.2.2.2

theorem same (x d) : Certified x d ↔ Dated x d ∧ last x=d.wire.time := by
  unfold Certified Dated last
  exact ⟨fun ⟨a,b,c,e,f,g,k,i,j,m⟩ => ⟨⟨a,b,c,e,f,g,i,j,m⟩,k⟩,
    fun ⟨⟨a,b,c,e,f,g,i,j,m⟩,k⟩ => ⟨a,b,c,e,f,g,k,i,j,m⟩⟩

def confirms (x : Docket) (r : Register) :=
  r.title==x.f.price.initial.b && r.asOf==last x && r.asOf.through r.known &&
  r.known.through x.known && r.subsisted==.yes

def Confirmed (x : Docket) (r : Register) :=
  r.title=x.f.price.initial.b ∧ r.asOf=last x ∧ r.asOf.through r.known=true ∧
  r.known.through x.known=true ∧ r.subsisted=.yes

def accept (x : Docket) (d : Receipt) (r : Option Register) :=
  checked x d && match r with
  | none => last x==d.wire.time
  | some p => confirms x p

def Enough (x : Docket) (d : Receipt) (r : Option Register) :=
  Dated x d ∧ match r with
  | none => last x=d.wire.time
  | some p => Confirmed x p

theorem enough (x d r) : accept x d r=true ↔ Enough x d r := by
  cases r <;> simp [accept,Enough,dated,confirms,Confirmed,and_assoc]

theorem solo (x d) : accept x d none=usable x d := by
  rw [Bool.eq_iff_iff,enough,usable_iff,same]
  rfl

def fits (x : Docket) (a : Moment) := fitsDate (atBirth x a).f
theorem conditions (x a) : fits x a=true ↔
    a.through x.f.price.initial.terms.due=true ∧
    a.through x.f.price.event.move.date=true ∧
    ∀ w, x.f.price.wire=some w → a.through w.time=true := upper ..

theorem all (x : Docket) (n s z) (h : (last x).through x.instant=true) :
    act (atBirth x (last x)) n=.ok (.ok (.posted s z)) ↔
     ∀ a, fits x a=true → Permitted (atBirth x a) n s z := allDates x (last x) n s z h
end Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound.Record
