import Dogma.HelperBasisEarlier




set_option autoImplicit false

namespace Dogma.Foreign.HelperBasis.TenderOnDay
open Actor



structure Span where
  since : Moment
  untilTime : Option Moment := none
  deriving DecidableEq, Repr

def Span.live (p : Span) (t : Moment) :=
  p.since.through t && p.untilTime.all (t.earlier ·)

def InForce (p : Span) (t : Moment) :=
  p.since.through t = true ∧ ∀ u, p.untilTime = some u → t.earlier u = true

theorem live_iff (p t) : Span.live p t = true ↔ InForce p t := by
  cases e : p.untilTime <;> simp [Span.live,InForce,Option.all,e]



inductive Term where
  | instant
  | calendar (debt : Bond) (period : Span) (clause : Timing.Clause)
  deriving DecidableEq, Repr



structure Edition where
  period : Span
  terms : Early.Setting
  deriving DecidableEq, Repr

structure Input where
  file : File
  term : Term
  places : List Standard.Rule
  place : Nat
  early : Option Edition := none
  deriving DecidableEq, Repr

def Input.time (x : Input) := x.file.frame.proposal.time

def applicable (x : Input) :=
  match x.term with
  | .instant => true
  | .calendar b p c =>
    b == x.file.frame.principal && p.live x.time && c.form == Timing.Form.date &&
      c.fixed == some (Timing.day x.file.due.day)

def Applies (x : Input) : Prop :=
  match x.term with
  | .instant => True
  | .calendar b p c =>
    b = x.file.frame.principal ∧ InForce p x.time ∧ c.form = .date ∧
      c.fixed = some (Timing.day x.file.due.day)

theorem applicable_iff (x) : applicable x = true ↔ Applies x := by
  cases h : x.term <;> simp [applicable,Applies,h,live_iff,and_assoc]

def setting (x : Input) : Option Early.Setting :=
  x.early.bind fun e => if e.period.live x.time then some e.terms else none

theorem setting_iff (x q) : setting x = some q ↔
    ∃ e, x.early = some e ∧ InForce e.period x.time ∧ e.terms = q := by
  simp only [setting,Option.bind_eq_some,← live_iff]
  exact exists_congr fun e => and_congr_right fun _ => by split <;> simp_all



def onDate (x : Input) :=
  match x.term with
  | .instant => false
  | .calendar _ _ _ => Timing.includes (Timing.day x.file.due.day) x.time

def CurrentDay (x : Input) :=
  (∃ b p c, x.term = .calendar b p c) ∧ x.time.day = x.file.due.day

theorem onDate_iff (x) : onDate x = true ↔ CurrentDay x := by
  cases h : x.term <;> simp [onDate,CurrentDay,h,Timing.only_day]

theorem phase_now (x b p c) (h : x.term = .calendar b p c) (a : Applies x) :
    Timing.phase c x.time = .now ↔ onDate x = true := by
  simp only [Applies,h] at a
  rw [Timing.now_iff]
  simp [onDate,h,a.2.2.2,Timing.day,Timing.exactly]

def reached (x : Input) := onDate x || x.file.due.through x.time
def late (x : Input) := !onDate x && x.file.due.earlier x.time

def Mature (x : Input) : Prop :=
  match x.term with
  | .instant => x.file.due.through x.time = true
  | .calendar .. => x.file.due.day ≤ x.time.day

def Passed (x : Input) : Prop :=
  match x.term with
  | .instant => x.file.due.earlier x.time = true
  | .calendar .. => x.file.due.day < x.time.day

theorem reached_iff (x) : reached x = true ↔ Mature x := by
  cases h : x.term <;> simp [reached,Mature,onDate,h,Timing.only_day,Moment.through_iff]
  omega

theorem late_iff (x) : late x = true ↔ Passed x := by
  rw [late,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,onDate_iff]
  cases h : x.term <;> simp [Passed,CurrentDay,h,Moment.before_iff]
  omega



def arrears (x : Input) := !onDate x && (plain x.file).overdue

theorem arrears_iff (x) : arrears x = true ↔
    (∃ k, x.file.frame.principal.object = .money k) ∧ Passed x ∧
      x.file.excuseDelay = false := by
  simp only [arrears,Bool.and_eq_true,Foreign.arrears_iff,Arrears,plain,
    ← late_iff,late,Input.time]
  exact ⟨fun ⟨d,m,l,e⟩ => ⟨m,⟨d,l⟩,e⟩,fun ⟨m,⟨d,l⟩,e⟩ => ⟨d,m,l,e⟩⟩

def clock (x : Input) (s : Early.Scope) :=
  if reached x then Ahead.Timing.due else Ahead.clock x.file s (setting x)


def inTime (x : Input) (s : Early.Scope) :=
  applicable x && (clock x s == .due || clock x s == .prior .yes)

theorem due_iff (x s) : clock x s = .due ↔ Mature x := by
  rw [← reached_iff]
  unfold clock
  split
  · simp_all
  · rename_i h
    cases setting x <;> simp [Ahead.clock,h]
    split <;> simp

theorem inTime_iff (x s) : inTime x s = true ↔
    Applies x ∧ (Mature x ∨ (¬Mature x ∧ Ahead.Permitted x.file s (setting x))) := by
  simp only [inTime,Bool.and_eq_true,applicable_iff,Bool.or_eq_true,beq_iff_eq,
    due_iff,← Ahead.permit_iff,← reached_iff]
  cases h : reached x <;> simp [clock,h]



def Restriction (x : Input) (s : Early.Scope) :=
  ∃ e, x.early = some e ∧ InForce e.period x.time ∧
    e.terms.claim = x.file.frame.principal ∧ e.terms.interestFreeLoan = false ∧
    Early.Grounded (Early.business s e.terms) e.terms false ∧
    ¬ Early.Grounded (Early.business s e.terms) e.terms true

theorem restricted (x s) (a : Applies x) (r : Restriction x s) :
    (clock x s = .prior .no ↔ ¬ Mature x) ∧
    (inTime x s = true ↔ Mature x) := by
  obtain ⟨e,q,l,b,u,n,y⟩ := r
  have k := (setting_iff x e.terms).mpr ⟨e,q,l,rfl⟩
  have z : Early.right s .illustration e.terms = .no :=
    (Early.decision_iff ..).2.2.mpr ⟨by simp [Early.Permit,y],Or.inr n⟩
  have t : Ahead.clock x.file s (setting x) = .prior .no := by
    simp [k,Ahead.clock,b,u,z]
  rw [← reached_iff]
  cases h : reached x <;> simp [inTime,applicable_iff,a,clock,h,t]

theorem boundary (x s) (h : x.term = .instant) (r : Restriction x s)
    (d : x.time.day = x.file.due.day) :
    (inTime x s = true ↔ x.file.due.pos ≤ x.time.pos) ∧
    (late x = true ↔ x.file.due.pos < x.time.pos) := by
  rw [(restricted x s (by simp [Applies,h]) r).2,late_iff]
  simp [Mature,Passed,h,Moment.through_iff,Moment.before_iff,d]

theorem allPositions (x s) (a : Applies x) (d : CurrentDay x) :
    clock x s = .due ∧ inTime x s = true ∧ late x = false ∧ arrears x = false := by
  have m := (onDate_iff x).mpr d
  simp [clock,reached,m,inTime,applicable_iff,a,late,arrears]

end Dogma.Foreign.HelperBasis.TenderOnDay
