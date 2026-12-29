import Dogma.ElectionSimultaneousLaw



set_option autoImplicit false
namespace Dogma.MixedElection.History.Both
open Alternative

inductive Order where
  | speechFirst
  | transferFirst
  deriving DecidableEq, Repr

def oral (e : Event) :=
  match e.what.way with
  | .oral .. => true
  | _ => false

def strict (h : History) :=
  h.plausible &&
    (h.xs.all fun x => !(h.relevant x && x.time == h.m.date) || oral x) &&
    !(h.xs.any h.crossing) &&
    !(h.xs.any (fun x => h.former x && Cession.Mail.undecided h.box x.time h.m))

def Ready (h : History) :=
  h.Facts ∧
  (∀ x ∈ h.xs, h.relevant x = true → x.time = h.m.date → ∃ u b, x.what.way = .oral u b) ∧
  (∀ x ∈ h.xs, h.crossing x ≠ true) ∧
  (∀ x ∈ h.xs, h.Former x → Cession.Mail.undecided h.box x.time h.m ≠ true)

theorem strict_iff (h) : strict h = true ↔ Ready h := by
  have one (x : Event) :
      (!(h.relevant x && x.time == h.m.date) || oral x) = true ↔
      (h.relevant x = true → x.time = h.m.date → ∃ u b, x.what.way = .oral u b) := by
    cases w : x.what.way <;> by_cases y : x.time = h.m.date <;>
      cases e : h.relevant x <;> simp [oral,w,e,y]
  simp only [strict,Ready,Bool.and_eq_true,List.all_eq_true,one,facts_iff,
    Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,former_iff,not_exists,not_and,and_assoc,Ne]

def prior (h : History) (o : Order) (x : Event) :=
  x.time.earlier h.m.date || (o == .speechFirst && x.time == h.m.date)

def later (h : History) (o : Order) (x : Event) :=
  h.m.date.earlier x.time || (o == .transferFirst && x.time == h.m.date)

theorem exactlyOne (h o x) : prior h o x = true ↔ later h o x = false := by
  have e : x.time = h.m.date ↔ x.time.day = h.m.date.day ∧ x.time.pos = h.m.date.pos := by
    cases x.time; cases h.m.date; simp
  cases o <;> simp [prior,later,←Bool.not_eq_true,Moment.before_iff,e] <;> omega

def left (h : History) (o : Order) := h.xs.filter (prior h o)
def right (h : History) (o : Order) := h.xs.filter (later h o)
def first (h : History) (o : Order) := (left h o).find? (can h.v h.old h.m.date)
def second (h : History) (o : Order) := (right h o).find? h.candidate

def Before (h : History) (o : Order) (x : Event) :=
  Decisive h.v h.old h.m.date (left h o) x
def StillFree (h : History) (o : Order) :=
  ∀ x ∈ left h o, ¬ Effective h.v h.old h.m.date x
def After (h : History) (o : Order) (x : Event) :=
  x ∈ right h o ∧ h.Eligible x ∧ ∀ y ∈ right h o, h.Eligible y → x.time.through y.time = true
def Fixed (h : History) (o : Order) (x : Event) :=
  Before h o x ∨ StillFree h o ∧ After h o x
def Free (h : History) (o : Order) :=
  StillFree h o ∧ ∀ y ∈ right h o, ¬ h.Eligible y

def pick (h : History) (o : Order) :=
  match first h o with
  | some x => some x
  | none => second h o

theorem picked (h o x) (g : Ready h) : pick h o = some x ↔ Fixed h o x := by
  have ok := g.1.2.2.2.2.2.2.1
  have a : first h o = some x ↔ Before h o x := first_iff _ _ _ _ _ (Trace.ordered_subset ok _)
  have b : second h o = some x ↔ After h o x := by
    rw [second,Trace.earliest _ (right h o) _ (Trace.ordered_subset ok _)]
    simp only [Trace.First,After,candidate_iff]
  have c : first h o = none ↔ StillFree h o := by
    simp only [first,Trace.missing,StillFree,Ne,can_iff]
  rw [pick,Fixed,←a,←b,←c]
  cases first h o <;> simp

theorem vacant (h o) : pick h o = none ↔ Free h o := by
  have a : first h o = none ↔ StillFree h o := by
    simp only [first,Trace.missing,StillFree,Ne,can_iff]
  have b : second h o = none ↔ ∀ y ∈ right h o, ¬ h.Eligible y := by
    simp only [second,Trace.missing,Ne,candidate_iff]
  rw [pick,Free,←a,←b]
  cases first h o <;> simp

end Dogma.MixedElection.History.Both
