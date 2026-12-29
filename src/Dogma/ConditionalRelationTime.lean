import Dogma.ConditionWindow
import Dogma.First




set_option autoImplicit false
namespace Dogma.Conditions.Relation

structure Watch where
  entries : List (Item Incident)
  stop : Moment
  now : Moment
  full : Evidence
  onAct : Bool
  deriving Repr, DecidableEq

def Watch.cut (w : Watch) := if w.stop.through w.now then w.stop else w.now

theorem within (w : Watch) (t : Moment) : t.through w.cut = true ↔
    t.through w.stop = true ∧ t.through w.now = true := by
  unfold Watch.cut
  split <;> rename_i h <;> simp only [Moment.through_iff] at * <;> omega

def checked (a : Term) (w : Watch) :=
  a.effective.through w.stop && w.full == .yes && Trace.ordered (through w.entries w.cut)

def Reliable (a : Term) (w : Watch) :=
  a.effective.through w.stop = true ∧ w.full = .yes ∧ Trace.Admissible (through w.entries w.cut)

theorem checked_iff (a w) : checked a w = true ↔ Reliable a w := by
  simp [checked, Reliable, Trace.ordered_iff, and_assoc]

inductive Cause where
  | act (event : Item Incident)
  | omission (deadline : Moment)
  deriving Repr, DecidableEq

def Cause.time : Cause → Moment
  | .act e => e.time
  | .omission t => t

def fits (a : Term) (e : Item Incident) :=
  e.deal == a.deal && e.what == a.content && a.effective.through e.time

def first (a : Term) (w : Watch) := (through w.entries w.cut).find? (fits a)


def Hit (a : Term) (w : Watch) (e : Item Incident) :=
  e ∈ w.entries ∧ e.deal = a.deal ∧ e.what = a.content ∧
  a.effective.through e.time = true ∧ e.time.through w.stop = true ∧ e.time.through w.now = true

theorem hit_iff (a w e) : Hit a w e ↔ e ∈ through w.entries w.cut ∧ fits a e = true := by
  simp [Hit, through, List.mem_filter, within, fits, and_assoc, and_left_comm, and_comm]

theorem first_iff (a w e) (ok : Reliable a w) :
    first a w = some e ↔ Hit a w e ∧ ∀ f, Hit a w f → e.time.through f.time = true := by
  rw [first, Trace.earliest _ _ _ ok.2.2]
  simp only [Trace.First, hit_iff, and_assoc]
  exact and_congr_right' (and_congr_right' (forall_congr' fun _ => Iff.symm and_imp))

theorem absent_iff (a w) : first a w = none ↔ ¬ ∃ e, Hit a w e := by
  simp only [first, Trace.missing, hit_iff, not_exists, not_and, ne_eq]

theorem observed_iff (a w) : occurred a w.entries w.cut = true ↔ ∃ e, Hit a w e := by
  simp only [Window.recorded, Window.Present, Hit, within]

def trigger (a : Term) (w : Watch) : Option Cause :=
  if w.onAct then (first a w).map Cause.act
  else if w.stop.through w.now && !occurred a w.entries w.cut then some (.omission w.stop)
  else none

def Grounded (a : Term) (w : Watch) : Cause → Prop
  | .act e => w.onAct = true ∧ Hit a w e ∧ ∀ f, Hit a w f → e.time.through f.time = true
  | .omission t => w.onAct = false ∧ w.stop.through w.now = true ∧
      (¬ ∃ e, Hit a w e) ∧ w.stop = t

theorem trigger_iff (a w c) (ok : Reliable a w) :
    trigger a w = some c ↔ Grounded a w c := by
  have miss : occurred a w.entries w.cut = false ↔ ¬ ∃ e, Hit a w e := by
    rw [←observed_iff, Bool.not_eq_true]
  cases on : w.onAct <;> cases c <;>
    simp [trigger, on, Grounded, Option.map_eq_some, first_iff _ _ _ ok, miss,
      and_assoc] <;> split <;> simp_all [and_assoc]

theorem pending_iff (a w) (ok : Reliable a w) :
    trigger a w = none ↔ ¬ ∃ c, Grounded a w c := by
  simp only [←trigger_iff a w _ ok]
  cases trigger a w <;> simp

theorem moment (a w c) (ok : Reliable a w) (h : Grounded a w c) :
    a.effective.through c.time = true ∧ c.time.through w.stop = true ∧
      c.time.through w.now = true := by
  cases c with
  | act e =>
    obtain ⟨_,⟨_,_,_,l,r,n⟩,_⟩ := h
    exact ⟨l,r,n⟩
  | omission t =>
    obtain ⟨_,n,_,rfl⟩ := h
    exact ⟨ok.1, by simp [Cause.time, Moment.through], n⟩



theorem atEnd_iff (v a w) (ok : Reliable a w) (past : w.stop.through w.now = true) :
    Window.atEnd v a w.entries w.stop w.now w.full w.onAct = some .yes ↔
    Window.Covered v a ∧ (∃ c, Grounded a w c) := by
  have ord := (Trace.ordered_iff _).mpr ok.2.2
  have last : w.cut = w.stop := if_pos past
  have enabled : Window.allowed v a = true ↔ Window.Covered v a := by
    simp [Window.allowed, Window.Covered, catalogue, and_assoc]
  have empty : first a w = none ↔ ¬ occurred a w.entries w.cut = true := by
    rw [absent_iff, observed_iff]
  rw [last] at ord empty
  simp only [Window.atEnd, ok.1, past, ord, ok.2.1, Bool.true_and, if_true,
    ←enabled, ←trigger_iff a w _ ok, trigger, last]
  cases h : first a w <;> cases r : occurred a w.entries w.stop <;>
    simp [h,r] at empty
  all_goals cases w.onAct <;> cases Window.allowed v a <;>
    simp [Window.found, Evidence.options, Evidence.conclude, Evidence.allows]



theorem closing (a w) (ok : Reliable a w) (past : w.stop.through w.now = true) :
    ((∃ z, Grounded a {w with onAct := true} z) ↔ Window.Present a w.entries w.stop) ∧
    (∀ z, Grounded a {w with onAct := false} z ↔
       ¬ Window.Present a w.entries w.stop ∧ z = .omission w.stop) := by
  have present : Window.Present a w.entries w.stop ↔ ∃ e, Hit a w e := by
    rw [←Window.recorded, ←observed_iff, show w.cut = w.stop from if_pos past]
  constructor
  · rw [present]
    constructor
    · rintro ⟨z,h⟩
      cases z with
      | act e => exact ⟨e,h.2.1⟩
      | omission t => have bad : true = false := h.1; contradiction
    · intro hit
      cases k : first a w with
      | none => exact False.elim ((absent_iff ..).mp k hit)
      | some e => exact ⟨.act e,rfl,(first_iff _ _ _ ok).mp k⟩
  · intro z
    cases z with
    | act e => simp [Grounded]
    | omission t =>
      change (false = false ∧ w.stop.through w.now = true ∧
        (¬ ∃ e, Hit a w e) ∧ w.stop = t) ↔ _
      simp [past,present,eq_comm (a := t)]

end Dogma.Conditions.Relation
