import Dogma.CareStandard



set_option autoImplicit false
namespace Dogma.Redress.Fault.Conduct.Notes

structure Action where
  debt : Bond
  context : Key
  need : Need
  actor : Person
  deriving Repr,DecidableEq

structure Submission where
  byWhom : Person
  sent : Moment
  weight : Option Finding
  deriving Repr,DecidableEq

structure Description where
  debt : Bond
  context : Key
  need : Need
  maker : Person

  event : Option Key
  filed : Option Submission
  deriving Repr,DecidableEq

abbrev Act := Item Action
abbrev Note := Item Description

structure Archive where
  acts : List Act
  notes : List Note
  deriving Repr,DecidableEq

def visibleAt {α : Type} (xs : List (Item α)) (t : Moment) :=
  xs.filter fun e => e.time.through t

def wellFormed (a : Archive) (t : Moment) :=
  let es := visibleAt a.acts t
  let ns := visibleAt a.notes t
  Trace.ordered es && Trace.ordered ns && EventKeys.disjoint es ns

def timely (z : Setting) (d : Need) (e : Act) :=
  e.deal==z.i.debt.deal && e.what.debt==z.i.debt &&
    e.what.context==z.context && e.what.need==d &&
    e.what.actor==z.i.debt.debtor && e.time.through d.due

def did (z : Setting) (a : Archive) (d : Need) (t : Moment) :=
  (visibleAt a.acts t).any (timely z d)

def linked (z : Setting) (d : Need) (p : Note) :=
  p.deal==z.i.debt.deal && p.what.debt==z.i.debt &&
    p.what.context==z.context && p.what.need==d

def reports (z : Setting) (d : Need) (p : Note) (e : Act) :=
  timely z d e && p.what.event==some e.uid && e.time.through p.time

def saved (z : Setting) (a : Archive) (d : Need) (t : Moment) :=
  (visibleAt a.notes t).any fun p => linked z d p && p.what.maker==z.i.debt.debtor &&
    (visibleAt a.acts t).any (reports z d p)

theorem record (z a d t) : saved z a d t=true ↔
    ∃ p∈a.notes,p.time.through t=true ∧ linked z d p=true ∧ p.what.maker=z.i.debt.debtor ∧
      ∃ e∈a.acts,e.time.through t=true ∧ timely z d e=true ∧
        p.what.event=some e.uid ∧ e.time.through p.time=true := by
  simp [saved,visibleAt,List.any_eq_true,List.mem_filter,reports,and_assoc]

theorem existsAct (z a d t) (h : saved z a d t=true) : did z a d t=true := by
  obtain ⟨_,_,_,_,_,e,i,k,u,_⟩ := (record ..).mp h
  exact List.any_eq_true.mpr ⟨e,List.mem_filter.mpr ⟨i,k⟩,u⟩

def accepted (p : Note) (t : Moment) (s : Submission) (f : Finding) :=
  if !p.time.through s.sent || !s.sent.through f.atTime then Evidence.conflict
  else visible f t

def weight (p : Note) (t : Moment) :=
  match p.what.filed with
  | none => Evidence.unknown
  | some s =>
    if s.sent.through t then
      match s.weight with
      | none => .unknown
      | some f => if f.atTime.through t then accepted p t s f else .unknown
    else .unknown

theorem used (p t) : weight p t=.yes ↔
    ∃ s,p.what.filed=some s ∧ s.sent.through t=true ∧
      ∃ f,s.weight=some f ∧ f.atTime.through t=true ∧
        p.time.through s.sent=true ∧ s.sent.through f.atTime=true ∧ f.fact=.yes := by
  cases e : p.what.filed with
  | none => simp [weight,e]
  | some s =>
    cases g : s.weight with
    | none => simp [weight,e,g]
    | some f =>
      cases h : s.sent.through t <;> cases b : f.atTime.through t <;>
        simp [weight,e,g,h,b,accepted,visible]
      cases i : p.time.through s.sent <;> cases j : s.sent.through f.atTime <;> simp [i,j]

def contribution (z : Setting) (a : Archive) (d : Need) (t : Moment) (p : Note) :=
  if linked z d p then
    match weight p t with
    | .yes =>
      match p.what.event with
      | none => if d.due.through p.time then Evidence.no else .conflict
      | some _ => if (visibleAt a.acts t).any (reports z d p) then .yes else .conflict
    | .conflict => .conflict
    | _ => .unknown
  else .unknown

def evidence (z : Setting) (a : Archive) (d : Need) (t : Moment) :=
  (visibleAt a.notes t).foldr (fun p x => (contribution z a d t p).meet x) Evidence.unknown

theorem all (z a d t b) : (evidence z a d t).allows b=true ↔
    ∀ p∈a.notes,p.time.through t=true → (contribution z a d t p).allows b=true := by
  suffices h : ∀ ns : List Note,
      (ns.foldr (fun p x => (contribution z a d t p).meet x) Evidence.unknown).allows b=true ↔
      ∀ p∈ns,(contribution z a d t p).allows b=true by
    simp [evidence,h,visibleAt,List.mem_filter]
  intro ns
  induction ns with
  | nil => simp [Evidence.allows]
  | cons p ns ih => simp [Evidence.meet_iff,ih]

theorem relies (z a d t) (h : evidence z a d t=.yes) :
    ∃ p∈a.notes,p.time.through t=true ∧ linked z d p=true ∧ weight p t=.yes ∧
      ∃ e∈a.acts,e.time.through t=true ∧ timely z d e=true ∧
        p.what.event=some e.uid ∧ e.time.through p.time=true := by
  have y : ∀ p∈a.notes,p.time.through t=true → (contribution z a d t p).allows true=true :=
    (all ..).mp (by rw [h];rfl)
  have no : ¬ (evidence z a d t).allows false=true := by rw [h];decide
  apply Classical.byContradiction
  intro miss
  apply no
  rw [all]
  intro p i v
  have k := y p i v
  cases m : linked z d p <;> cases g : weight p t <;>
    simp [-List.any_eq_true,contribution,m,g,Evidence.allows] at k ⊢
  cases e : p.what.event with
  | none => cases v1 : d.due.through p.time <;> simp [e,v1,Evidence.allows] at k
  | some j =>
    cases r : (visibleAt a.acts t).any (reports z d p) with
    | false => simp [-List.any_eq_true,e,r,Evidence.allows] at k
    | true =>
      obtain ⟨q,b,o⟩ := List.any_eq_true.mp r
      obtain ⟨q1,q2⟩ := List.mem_filter.mp b
      simp only [reports,Bool.and_eq_true,beq_iff_eq] at o
      exact False.elim (miss ⟨p,i,v,m,g,q,q1,q2,o.1.1,o.1.2,o.2⟩)

end Dogma.Redress.Fault.Conduct.Notes
