import Dogma.LinkedRefund


set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12500000
namespace Dogma.RefundDoubt.Other.Linked
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)


inductive Mode where
  | ordinary
  | compareLiteral
  deriving Repr, DecidableEq

def used (s : Packet) (q : Question) (c : Case) (m : Model.Recourse) (x : Cell) :=
  decide (m ∈ x.history.actual.payments) && x.history.e.claim.source == m.source &&
  x.history.pick q.plan.election == some Path.repeatRegress &&
  x.history.e.file.otherKnowledge == Evidence.yes && x.facts.otherKnowledge &&
  x.history.e.file.delivered == Evidence.no && !x.facts.delivered &&
  decide (0 < x.history.actual.paid) && decide (Path.repeatRegress ∈ routes s q c x)

def Used (s : Packet) (q : Question) (c : Case) (m : Model.Recourse) (x : Cell) :=
  m ∈ x.history.actual.payments ∧ x.history.e.claim.source=m.source ∧
  x.history.pick q.plan.election = some Path.repeatRegress ∧
  x.history.e.file.otherKnowledge=Evidence.yes ∧ x.facts.otherKnowledge=true ∧
  x.history.e.file.delivered=Evidence.no ∧ x.facts.delivered=false ∧
  0 < x.history.actual.paid ∧ Path.repeatRegress ∈ routes s q c x

theorem used_iff (s q c m x) : used s q c m x=true ↔ Used s q c m x := by
  simp only [used,Used,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    Bool.not_eq_true',and_assoc]

def bad (i : Request) (f : Frame) (m : Model.Recourse) :=
  (returns i.input).any fun e =>
    marks i.input.story.rules e == [m] &&
    (item f.book.answer.principal i.input.story.rules e).isSome &&
    match authorize f.book.answer.principal i.input.evidence i.input.story.rules e with
    | .error (.condition .excluded) => true
    | _ => false

def Excluded (i : Request) (f : Frame) (m : Model.Recourse) :=
  ∃ e ∈ returns i.input, marks i.input.story.rules e = [m] ∧
    (∃ p, Traced f.book.answer.principal i.input.story.rules e p) ∧
    authorize f.book.answer.principal i.input.evidence i.input.story.rules e =
      .error (.condition .excluded)

theorem bad_iff (i f m) : bad i f m = true ↔ Excluded i f m := by
  have val (a : Option Payment) : a.isSome = true ↔ ∃ p, a = some p := by
    cases a <;> simp
  simp only [bad,Excluded,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    val,item_iff,and_assoc]
  apply exists_congr
  intro e
  cases authorize f.book.answer.principal i.input.evidence i.input.story.rules e with
  | ok => simp
  | error r =>
    cases r <;> simp
    rename_i u
    cases u <;> simp

def compare (mode : Mode) (i : Request) (s : Packet) (q : Question) (c : Case)
    (m : Model.Recourse) :=
  mode == Mode.compareLiteral && q.plan.notice == Repeat.Reading.mk .delivery .literal &&
  i.payouts.isEmpty && m.path == Path.repeatRegress && m.source != q.discharge &&
  c.sheet.stamp == Stamp.conditional m.payment .excluded && bad i c.sheet m &&
  c.costs.any (used s q c m)

def Opinion (mode : Mode) (i : Request) (s : Packet) (q : Question) (c : Case)
    (m : Model.Recourse) :=
  mode = .compareLiteral ∧ q.plan.notice = ⟨.delivery,.literal⟩ ∧
  i.payouts = [] ∧ m.path = .repeatRegress ∧ m.source ≠ q.discharge ∧
  c.sheet.stamp = .conditional m.payment .excluded ∧ Excluded i c.sheet m ∧
  ∃ x ∈ c.costs, Used s q c m x

theorem compare_iff (mode i s q c m) :
    compare mode i s q c m=true ↔ Opinion mode i s q c m := by
  have nil (a : List DerivedReturn.Payout) : a.isEmpty=true ↔ a=[] := by
    cases a <;> simp [List.isEmpty]
  simp only [compare,Opinion,Bool.and_eq_true,nil,beq_iff_eq,bne_iff_ne,bad_iff,
    List.any_eq_true,used_iff,and_assoc]

theorem notAuthorized {mode i s q c m} (h : Opinion mode i s q c m)
    (r : Ready .separate i s q c.sheet) :
    Integrated.evaluate i strict =
      .error (.history (.primary (.recovery m.payment (.condition .excluded)))) ∧
    Excluded i c.sheet m ∧ ∃ x ∈ c.costs, Used s q c m x := by
  obtain ⟨_,_,_,_,_,e,w⟩ := h
  have g := r.2.1
  rw [e] at g
  exact ⟨g.2.1,w⟩

end Dogma.RefundDoubt.Other.Linked
