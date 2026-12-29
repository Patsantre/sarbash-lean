import Dogma.Secondary




set_option autoImplicit false
namespace Dogma.Secondary
inductive Clock where | receipt | dispatch
  deriving DecidableEq, Repr

def date (v : Clock) (r : Answer) :=
  if v == Clock.receipt then r.what.received else some r.time

def silent (v : Clock) (c : Call) (r : Option Answer) (cut : Moment) :=
  c.what.deadline.any (fun endAt => endAt.earlier cut &&
    !((r.bind (date v)).any (fun u => u.through endAt)))

theorem silence_iff (v : Clock) (c : Call) (r : Option Answer) (cut : Moment) :
    silent v c r cut = true ↔
    ∃ last, c.what.deadline = some last ∧ last.earlier cut = true ∧
      ¬∃ e u, r = some e ∧ date v e = some u ∧ u.through last = true := by
  unfold silent
  cases c.what.deadline <;> cases r <;> simp [Option.any,Option.bind]
  rename_i last x
  cases date v x <;> simp [Option.any]

def denied (r : Option Answer) (cut : Moment) :=
  match r with
  | none => 0
  | some e => if e.what.received.any (fun t : Moment => t.earlier cut) then e.what.refused else 0

theorem denial_iff (r : Option Answer) (cut : Moment) (n : Nat) (pos : 0 < n) :
    n ≤ denied r cut ↔
      ∃ e d, r = some e ∧ e.what.received = some d ∧ d.earlier cut = true ∧ n ≤ e.what.refused := by
  cases r with
  | none => simp [denied,Nat.ne_of_gt pos]
  | some e =>
    cases h : e.what.received <;> simp [denied,h,Option.any,Nat.ne_of_gt pos]
    split <;> simp_all [Nat.ne_of_gt pos]

structure History where
  request : Call
  answer : Option Answer
  deriving Repr, DecidableEq

def applies (v : Version) (a : Relation) (due cut : Moment) (h : History) :=
  existsAt v a cut && addressed a due cut h.request && h.answer.all (valid h.request)

def schedule (v : Clock) (h : History) (cut : Moment) :=
  if silent v h.request h.answer cut then h.request.what.amount else denied h.answer cut

theorem schedule_iff (v : Clock) (h : History) (cut : Moment) (n : Nat)
    (limit : n ≤ h.request.what.amount) (pos : 0 < n) :
    n ≤ schedule v h cut ↔
      (∃ last, h.request.what.deadline = some last ∧ last.earlier cut = true ∧
        ¬∃ e u, h.answer = some e ∧ date v e = some u ∧ u.through last = true) ∨
      (∃ e d, h.answer = some e ∧ e.what.received = some d ∧ d.earlier cut = true ∧
        n ≤ e.what.refused) := by
  rw [←silence_iff,←denial_iff h.answer cut n pos]
  cases b : silent v h.request h.answer cut <;> simp [schedule,b,limit]

def prelim (v : Version) (w : Clock) (a : Relation) (due cut : Moment)
    (h : Option History) : Option Nat :=
  match h with
  | none => some 0
  | some q =>
    if applies v a due cut q then some (schedule w q cut) else none

theorem prelim_iff (v : Version) (w : Clock) (a : Relation) (due cut : Moment)
    (h : Option History) (n : Nat) :
    prelim v w a due cut h = some n ↔
    (h = none ∧ n = 0) ∨ ∃ q, h = some q ∧ Established v a cut ∧
       addressed a due cut q.request = true ∧ (∀ e, q.answer = some e → valid q.request e = true) ∧
       schedule w q cut = n := by
  cases h with
  | none => simp [prelim,eq_comm (a:=n)]
  | some q =>
    have k : q.answer.all (valid q.request) = true ↔ ∀ e, q.answer = some e → valid q.request e = true := by
      cases q.answer <;> simp [Option.all]
    simp [prelim,applies,source_iff,k,and_assoc]

theorem bounded (v : Version) (w : Clock) (a : Relation) (due cut : Moment)
    (h : Option History) (n : Nat) (ok : prelim v w a due cut h = some n) : n ≤ a.debt.units := by
  rcases (prelim_iff ..).mp ok with ⟨_,rfl⟩|⟨q,_,_,x,j,rfl⟩
  · exact Nat.zero_le _
  have le := ((addressed_iff ..).mp x).2.2.2.2.2.1
  unfold schedule
  split
  · exact le
  unfold denied
  cases e : q.answer with
  | none => simp
  | some m =>
    have t := ((valid_iff ..).mp (j m e)).2.2.2.2.2.1
    simp;split <;> omega

end Dogma.Secondary
