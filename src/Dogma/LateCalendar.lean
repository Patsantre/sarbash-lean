import Dogma.MixedAward
import Dogma.DefaultTime
import Dogma.ReceiptCases
import Dogma.RefusalCases
set_option autoImplicit false
namespace Dogma.Redress.Delay

structure Part where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr
def Part.covers (p : Part) (n : Nat) := decide (p.lo≤n ∧ n<p.hi)
def Part.fits (p : Part) (n : Nat) := decide (p.lo<p.hi ∧ p.hi≤n)
def Part.members (p : Part) := (throughZero p.hi).filter p.covers

theorem part (p i) : i ∈ Part.members p ↔ p.lo≤i ∧ i<p.hi := by
  simp [Part.members,Part.covers,List.mem_filter,throughZero_iff]; omega

structure Span where
  debt : Bond
  part : Part
  start : Moment
  finish : Moment
  prevents : Bool
  justifiedHold : Bool
  deriving DecidableEq, Repr

def affects (b : Bond) (n : Nat) (g : Span) :=
  g.debt==b && g.part.fits b.units && g.part.covers n && g.start.earlier g.finish
def ongoing (g : Span) (t : Moment) := g.start.through t && t.earlier g.finish
def excuse (g : Span) := g.prevents || g.justifiedHold



theorem intersection (g : Span) (a b : Moment) (s : g.start.earlier g.finish=true)
    (p : a.earlier b=true) :
    (∃ t, a.through t=true ∧ t.earlier b=true ∧ ongoing g t=true) ↔
      a.earlier g.finish=true ∧ g.start.earlier b=true := by
  simp only [ongoing,Bool.and_eq_true,Moment.before_iff,Moment.through_iff] at *
  constructor
  · rintro ⟨t,h,u,k,f⟩
    constructor <;> omega
  intro h
  by_cases z : g.start.day<a.day ∨ g.start.day=a.day ∧ g.start.pos≤a.pos
  · exact ⟨a,by omega,by omega,z,by omega⟩
  exact ⟨g.start,by omega,by omega,by omega,by omega⟩

structure Calendar where
  debt : Bond
  due : Moment
  stops : List (Part × Moment)
  barriers : List Span
  deriving DecidableEq, Repr



def openAt (c : Calendar) (n : Nat) (t : Moment) :=
  decide (n<c.debt.units) && c.stops.all (fun p => !p.1.covers n || t.earlier p.2)

def creditor (c : Calendar) (n : Nat) (t : Moment) :=
  openAt c n t && c.barriers.any (fun g => affects c.debt n g && ongoing g t)
def prevents (c : Calendar) (n : Nat) (t : Moment) :=
  c.barriers.any (fun g => affects c.debt n g && ongoing g t && g.prevents)
def paused (c : Calendar) (n : Nat) (t : Moment) :=
  c.barriers.any (fun g => affects c.debt n g && ongoing g t && excuse g)

inductive Status where | exclusion | sanctionsOnly deriving DecidableEq, Repr
def late (v : Status) (c : Calendar) (n : Nat) (t : Moment) :=
  openAt c n t && c.due.earlier t && !(v==Status.exclusion && paused c n t)
def lateDebt (c : Calendar) (n : Nat) (t : Moment) := late .exclusion c n t

theorem excludes (c n t) (h : prevents c n t=true) :
    lateDebt c n t=false ∧ (openAt c n t=true → creditor c n t=true) := by
  obtain ⟨g,m,h,r,k⟩ := (show ∃ g ∈ Calendar.barriers c, affects c.debt n g=true ∧
      ongoing g t=true ∧ g.prevents=true by simpa [prevents,List.any_eq_true,and_assoc] using h)
  have q : paused c n t=true := (List.any_eq_true ..).mpr ⟨g,m,by simp [h,r,excuse,k]⟩
  refine ⟨by simp [lateDebt,late,q],fun s => ?_⟩
  exact (Bool.and_eq_true ..).mpr ⟨s,(List.any_eq_true ..).mpr ⟨g,m,by simp [h,r]⟩⟩

theorem debtor_iff (c n t) : lateDebt c n t=true ↔
    openAt c n t=true ∧ c.due.earlier t=true ∧
    ∀ g ∈ c.barriers, affects c.debt n g=true → ongoing g t=true → excuse g=false := by
  simp [lateDebt,late,paused,and_assoc]
  intro _ _
  rw [← Bool.not_eq_true]
  simp [List.any_eq_true]

theorem prevention_iff (c n t) (alive : openAt c n t=true)
    (past : c.due.earlier t=true)
    (noHold : ∀ g ∈ c.barriers, affects c.debt n g=true → ongoing g t=true →
      g.justifiedHold=false) :
    lateDebt c n t=false ↔ prevents c n t=true := by
  constructor
  · intro h
    have stopped : paused c n t=true := by simpa [lateDebt,late,alive,past] using h
    obtain ⟨g,m,sub⟩ := (List.any_eq_true ..).mp stopped
    obtain ⟨⟨hit,now⟩,why⟩ := (by simpa only [Bool.and_eq_true] using sub :
      (affects c.debt n g=true ∧ ongoing g t=true) ∧ excuse g=true)
    have cannot : g.prevents=true := by simpa [excuse,noHold g m hit now] using why
    exact (List.any_eq_true ..).mpr ⟨g,m,by simp [hit,now,cannot]⟩
  exact fun h => (excludes c n t h).1

def blocked (v : Status) (c : Calendar) (n : Nat) (a b : Moment) :=
  v==Status.exclusion && c.barriers.any (fun g =>
    affects c.debt n g && excuse g && a.earlier g.finish && g.start.earlier b)

theorem overlap (c n) (a b : Moment) (p : a.earlier b=true) :
    blocked .exclusion c n a b=true ↔
      ∃ t, a.through t=true ∧ t.earlier b=true ∧ paused c n t=true := by
  simp only [blocked,beq_self_eq_true,true_and, Bool.and_eq_true,List.any_eq_true,paused]
  constructor
  · rintro ⟨g,m,⟨⟨h,r⟩,f⟩,u⟩
    obtain ⟨t,i,j,k⟩ := (intersection g a b ((Bool.and_eq_true ..).mp h).2 p).mpr ⟨f,u⟩
    exact ⟨t,i,j,g,m,⟨h,k⟩,r⟩
  rintro ⟨t,i,j,g,m,⟨h,k⟩,r⟩
  obtain ⟨f,u⟩ := (intersection g a b ((Bool.and_eq_true ..).mp h).2 p).mp ⟨t,i,j,k⟩
  exact ⟨g,m,⟨⟨h,r⟩,f⟩,u⟩

def continuous (v : Status) (c : Calendar) (n : Nat) (a b : Moment) :=
  a.earlier b && c.due.earlier a && decide (n<c.debt.units) &&
    c.stops.all (fun y => !y.1.covers n || b.through y.2) && !blocked v c n a b

end Dogma.Redress.Delay
