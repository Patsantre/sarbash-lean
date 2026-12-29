import Dogma.EndLawLine
set_option autoImplicit false
namespace Dogma.EndConsequences.Reach.Specific.Apart
open EndScope






structure Grounding where
  view : View
  reading : Reading
  bases : List Basis
  event : Event
  deriving Repr, DecidableEq

def atEvent (d : Record) (t : Line) (g : Grounding) : File :=
  {file d t with pact:={d.pact with effective:=g.event.occurred}}

def noTie (d : Record) (t : Line) (g : Grounding) :=
  d.history.all fun p => !t.price.direct p || p.time != g.event.occurred

def gate (d : Record) (t : Line) (g : Grounding) :=
  certified d t && g.event.method != .mutual && (clauses d.pact t.part).isEmpty &&
    noTie d t g && valid (atEvent d t g)

def Bound (d : Record) (t : Line) (g : Grounding) (n : Nat) :=
  Listed d t ∧ g.event.method ≠ .mutual ∧ clauses d.pact t.part = [] ∧
  (∀ p ∈ d.history, Qualifies t.price p → p.time ≠ g.event.occurred) ∧
  Accounted (atEvent d t g) n

theorem gate_iff (d t g n) :
    (gate d t g = true ∧ total (entries (atEvent d t g)) = n) ↔ Bound d t g n := by
  have tie : noTie d t g = true ↔
      ∀ p ∈ d.history, Qualifies t.price p → p.time ≠ g.event.occurred := by
    simp only [noTie,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne,
      ←direct_iff]
    constructor
    · intro x p m h
      exact (x p m).resolve_left (by simp [h])
    intro x p m
    cases h : t.price.direct p
    · exact .inl rfl
    exact .inr (x p m h)
  have none (cs : List Clause) : cs.isEmpty = true ↔ cs = [] := by
    cases cs <;> simp [List.isEmpty]
  simp only [gate,Bound,Bool.and_eq_true,listed_iff,bne_iff_ne,tie,none,
    and_assoc,valid_iff]

def resolve (d : Record) (a : Appendix) (t : Line) (g : Grounding) :=
  inspect (inquiry (atEvent d t g) (atLine d a t).law) none

def inspectEvent (d : Record) (a : Appendix) (t : Line) (g : Grounding) : Option Result :=
  if gate d t g then
    (finish g.view g.reading t.part.debt g.bases g.event t.part.units d.cut).map fun n =>
      ⟨n,entries (atEvent d t g),total (entries (atEvent d t g)),resolve d a t g⟩
  else none

def Meaning (d : Record) (a : Appendix) (t : Line) (g : Grounding) (z : Result) :=
  Bound d t g z.paid ∧
  Terminated g.view g.reading t.part.debt g.bases g.event t.part.units d.cut z.remaining ∧
  z.payments = entries (atEvent d t g) ∧ z.report = resolve d a t g

theorem inspect_iff (d a t g z) : inspectEvent d a t g = some z ↔ Meaning d a t g z := by
  cases z with
  | mk n ps paid report =>
    simp only [inspectEvent,Meaning,←gate_iff,←finish_iff]
    cases gate d t g <;>
      cases finish g.view g.reading t.part.debt g.bases g.event t.part.units d.cut <;>
      simp [eq_comm,and_assoc,and_left_comm,and_comm]

def evaluate (d : Record) (a : Appendix) (t : Line) : Option Grounding → Option Result
  | none => query d a t
  | some g => inspectEvent d a t g

theorem ordinary (d a t) : evaluate d a t none = query d a t := rfl

theorem source {d a t g z} (e : evaluate d a t (some g) = some z) (k n v) :
    .rule k n ∈ z.report.reasons v ↔ ∃ s,
      ((s,Rule.mk k n v) ∈ d.law.laws ∨ (ref t,s,Rule.mk k n v) ∈ a.laws) ∧
      Applies (atEvent d t g) s := by
  rw [((inspect_iff ..).mp e).2.2.2,resolve,reasons]
  simp only [Why,Present,atLine,Joint.append,portion_iff]

theorem noAgreement {d a t g z} (e : evaluate d a t (some g) = some z) (v) :
    Source.agreement ∉ z.report.reasons v := by
  rw [((inspect_iff ..).mp e).2.2.2,resolve,reasons]
  simp [Why]

theorem missing {d a t g z} (e : evaluate d a t (some g) = some z) (k) :
    .coverage k ∈ z.report.ask ↔ ¬ ∃ s,
      ((s,k) ∈ d.law.examined ∨ (ref t,s,k) ∈ a.examined) ∧
      Applies (atEvent d t g) s := by
  rw [((inspect_iff ..).mp e).2.2.2,resolve,incomplete]
  simp only [Checked,atLine,Joint.append,portion_iff]


theorem elsewhere (d a t g) (b : Agreement)
    (u : clauses d.pact t.part = []) (w : clauses b t.part = []) :
    inspectEvent {d with pact:=b} a t g = inspectEvent d a t g := by
  simp only [inspectEvent,gate,w,u]
  rfl

end Dogma.EndConsequences.Reach.Specific.Apart
