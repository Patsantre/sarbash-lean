import Dogma.CessionAnswers
import Dogma.CessionBalanceProof




set_option autoImplicit false
namespace Dogma.Cession.Mail.WithoutLetter.Common
open Outcomes Bank.Remainder

structure Reply where
  move : Move
  debtor : Person
  creditor : Person
  object : Object
  dateReached : Bool
  defence : Defence
  deriving Repr, DecidableEq

def inquiry (q : Case) (u : Book) : Option Reply := do
  let m ← u.state.history.getLast?
  let a := u.state.current
  if q.inventory = .yes ∧ datesIn q.mail q.date u.state.history = true then
    return ⟨m,a.b.debtor,a.b.creditor,a.b.object,a.terms.due.through q.date,
      decideProof q.mail m q.date a.b.units q.inventory⟩
  else none

def Justifies (q : Case) (u : Book) (d : Reply) :=
  let a := u.state.current
  u.state.history.getLast? = some d.move ∧ q.inventory = .yes ∧
    (∀ m ∈ u.state.history, ConsistentDates q.mail m q.date) ∧
    a.b.debtor = d.debtor ∧ a.b.creditor = d.creditor ∧ a.b.object = d.object ∧
    a.terms.due.through q.date = d.dateReached ∧
    Justified q.mail d.move q.date a.b.units q.inventory d.defence

theorem inquiry_iff (q u d) : inquiry q u = some d ↔ Justifies q u d := by
  unfold inquiry Justifies
  cases d
  cases u.state.history.getLast? with
  | none => simp
  | some m =>
    by_cases g : q.inventory = .yes ∧ datesIn q.mail q.date u.state.history = true
    · simp only [bind,Option.bind,if_pos g,pure,Option.pure_def,Option.some.injEq,
        Reply.mk.injEq,←chainDates,←decide_iff,g.1,g.2,true_and,if_true]
      exact and_congr_right fun e => by rw [e]
    simp only [bind,Option.bind,if_neg g,Option.some.injEq,←chainDates]
    exact iff_of_false (fun e => by cases e) (fun z => g ⟨z.2.1,z.2.2.1⟩)

def read (q : Case) := Outcomes.answer q.right q.mail q.date q.moves (inquiry q)

def Course (q : Case) (p : Schedule) (u : Book) :=
  play q.mail p (initial q.right) (atDate q.date q.moves) = some u

theorem read_iff (q d) : read q = some d ↔
    Trace.Admissible (atDate q.date q.moves) ∧
    ∀ p, Consistent q.mail p → ∃ u, Course q p u ∧ Justifies q u d := by
  simp only [read,every,inquiry_iff,Course]

theorem witness {q d} (h : read q = some d) :
    ∃ u, Course q (fun _ => q.mail) u ∧ Justifies q u d :=
  ((read_iff ..).mp h).2 _ (constant q.mail)

theorem each {q d p u} (a : read q = some d) (c : Consistent q.mail p)
    (g : Course q p u) : Justifies q u d := by
  obtain ⟨y,k,l⟩ := ((read_iff ..).mp a).2 _ c
  have e := Option.some.inj (k.symm.trans g)
  cases e
  exact l

theorem basis {q d} (a : read q = some d) (b v)
    (r : d.defence = .decided b v) :
    q.inventory = .yes ∧
    (b = true ↔ ¬Demand.OldLetter q.mail q.date d.move ∧ ¬Demand.Shown q.mail q.date d.move) ∧
    Comment q.mail d.move q.date v ∧
    ∀ p u, Consistent q.mail p → Course q p u →
      u.state.current.b.creditor = d.creditor ∧ 0 < u.state.current.b.units := by
  obtain ⟨_,_,_,i,_,_,_,_,_,s⟩ := witness a
  rw [r] at s
  refine ⟨i,s.2.2.2.1,s.2.2.2.2,fun p u c g => ?_⟩
  obtain ⟨_,_,_,_,x,_,_,j⟩ := each a c g
  rw [r] at j
  exact ⟨x,j.1⟩

theorem divergence {q p r x y} (a : Consistent q.mail p) (b : Consistent q.mail r)
    (c : Course q p x) (e : Course q r y)
    (empty : x.state.current.b.units = 0) (pos : 0 < y.state.current.b.units) :
    read q = none := by
  cases h : read q with
  | none => rfl
  | some d =>
    obtain ⟨_,_,_,_,_,_,_,j⟩ := each h a c
    obtain ⟨_,_,_,_,_,_,_,l⟩ := each h b e
    rw [empty] at j
    cases u : d.defence <;> rw [u] at j l <;> simp [Justified] at j l <;> omega

end Dogma.Cession.Mail.WithoutLetter.Common
