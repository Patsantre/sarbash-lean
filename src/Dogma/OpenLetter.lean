import Dogma.OpenLetterBalance
set_option autoImplicit false
namespace Dogma.Cession.Mail.WithoutLetter.Common.Original
open Outcomes Bank.Remainder

structure Roll where
  move : Move
  state : State
  deriving Repr, DecidableEq

def seed (r : Right) (t : Moment) (xs : Series) : Option Roll :=
  match xs with
  | ⟨i,j,z,.pass m c a⟩::ys => do
    guard (Trace.ordered xs && j == r.b.deal && m.date == z && i == m.id)
    let s ← transfer (beginAt r) m c a
    guard (smaller s.current.b.deal t ys s.current.b.units)
    return ⟨m,s⟩
  | _ => none

def Accepted (r : Right) (t : Moment) (xs : Series) (o : Roll) :=
  Trace.Admissible xs ∧
  ∃ c a ys, xs = ⟨o.move.id,r.b.deal,o.move.date,.pass o.move c a⟩::ys ∧
    transfer (beginAt r) o.move c a = some o.state ∧
    Partial o.state.current.b.deal t ys o.state.current.b.units

theorem seed_iff (r t xs o) : seed r t xs = some o ↔ Accepted r t xs o := by
  cases xs with
  | nil => simp [seed,Accepted]
  | cons x ys =>
    obtain ⟨i,j,z,d⟩ := x
    cases d with
    | pay y => simp [seed,Accepted]
    | pass m c a =>
      simp only [seed,bind,Option.bind_eq_some,guard,pure,Option.pure_def]
      constructor
      · rintro ⟨_,k,s,w,_,e,h⟩
        split at k <;> try contradiction
        split at e <;> try contradiction
        cases h
        rename_i p q
        simp only [Bool.and_eq_true,beq_iff_eq,Trace.ordered_iff] at p
        obtain ⟨⟨⟨l,rfl⟩,rfl⟩,rfl⟩ := p
        exact ⟨l,c,a,ys,rfl,w,(smaller_iff ..).mp q⟩
      · rintro ⟨h,b,e,ds,u,w,p⟩
        cases o
        cases u
        exact ⟨(),by simp [Trace.ordered_iff,h],_,w,(),by simp [(smaller_iff ..).mpr p],rfl⟩

def addMail (q : Case) (b : Box) := {q with mail:=b,inventory:=.yes}

def Completion (q : Case) (m : Move) (b : Box) :=
  b.view = q.mail.view ∧ (∀ l ∈ q.mail.letters, l ∈ b.letters) ∧
  (∀ p ∈ q.mail.evidence, p ∈ b.evidence) ∧ ConsistentDates b m q.date ∧
  (q.inventory = .yes → b = q.mail)

theorem first {q : Case} {m} (ok : ConsistentDates q.mail m q.date) :
    Completion q m q.mail := ⟨rfl,fun _ a => a,fun _ a => a,ok,fun _ => rfl⟩

theorem original {q : Case} {m b} (ok : Completion q m b)
    (old : Demand.OldLetter q.mail q.date m) : Demand.OldLetter b q.date m := by
  obtain ⟨l,a,g,t⟩ := old
  exact ⟨l,ok.2.1 l a,by rw [ok.1];exact g,t⟩

def barred (t : Moment) (o : Roll) : Reply :=
  let a := o.state.current
  ⟨o.move,a.b.debtor,a.b.creditor,a.b.object,a.terms.due.through t,.decided false (some .excluded)⟩

def Valid (q : Case) (o : Roll) :=
  Accepted q.right q.date (atDate q.date q.moves) o ∧
  q.inventory ≠ .conflict ∧ ConsistentDates q.mail o.move q.date

def answer (q : Case) : Option Reply := do
  let o ← seed q.right q.date (atDate q.date q.moves)
  guard (q.inventory != .conflict && sequenceOK q.mail o.move q.date && Demand.old q.mail q.date o.move)
  return barred q.date o

theorem answer_iff (q d) : answer q = some d ↔
    ∃ o, Valid q o ∧ Demand.OldLetter q.mail q.date o.move ∧ barred q.date o = d := by
  simp only [answer,Valid,bind,Option.bind_eq_some,guard,pure,Option.pure_def,seed_iff]
  constructor
  · rintro ⟨o,h,_,g,j⟩
    split at g <;> try contradiction
    rename_i k
    simp only [Bool.and_eq_true,bne_iff_ne,sequence_iff,Demand.old_iff] at k
    exact ⟨o,⟨h,k.1.1,k.1.2⟩,k.2,Option.some.inj j⟩
  rintro ⟨o,⟨h,a,b⟩,t,rfl⟩
  exact ⟨o,h,(),by simp [a,sequence_iff,b,Demand.old_iff,t],rfl⟩

end Dogma.Cession.Mail.WithoutLetter.Common.Original
