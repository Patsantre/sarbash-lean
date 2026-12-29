import Dogma.SurplusMapBalance
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 8000000
namespace Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense distinct Unique)
open Inbox.Bases
open TwoReturns (main priorMarks Interpretation)

def separate (d : Dossier) (j : EventId) : Dossier :=
  let p := d.prior
  let b := p.base
  let s := b.story
  let raw := {s.raw with events:=d.events.filter fun e => e.id != j}
  let rules := {s.rules with reimbursements:=(priorMarks d).filter fun x => x.payment != j}
  {d with prior:={p with base:={b with story:={s with raw,rules}}}}

def portion (i : Request) (j : EventId) := {i with file:=separate i.file j}






def issue (i : Request) :=
  match (inspect i).checked with
  | .error (.history (.primary (.recovery j (.condition s)))) => some (j,s)
  | _ => none

theorem issue_iff (i j s) : issue i=some (j,s) ↔
    (inspect i).checked=.error (.history (.primary (.recovery j (.condition s)))) := by
  constructor
  · unfold issue
    split
    · rename_i k q p
      rintro h; cases h; exact p
    · intro h; contradiction
  · intro h; rw [issue,h]

def row (d : Dossier) (k : EventId) :=
  match d.events.filter (fun e => e.id==k) with
  | [e] => some e
  | _ => none

theorem row_iff (d k e) :
    row d k=some e ↔ d.events.filter (fun x => x.id==k)=[e] := by
  constructor
  · unfold row
    split
    · rename_i z h
      intro p; cases p; exact h
    · intro p; contradiction
  · intro h; rw [row,h]

structure Side where
  label : Model.Recourse
  source : Life.Event
  receipt : Life.Event
  reason : E.Status
  deriving DecidableEq

def check (i : Request) (u : Side) :=
  let d := i.file
  let m := u.label
  references i && Trace.ordered (chronology d) &&
  priorMarks d == [m] && m.path == .refund && m.source != m.payment &&
  row d m.source == some u.source && row d m.payment == some u.receipt &&
  u.source.debt == d.terms.debt &&
  u.source.fact == .paid d.terms.original d.terms.creditor d.terms.original (DerivedReturn.amount u.source) &&
  (atEvent u.source).earlier (atEvent u.receipt) &&
  stamped d m u.receipt &&
  (u.reason == .unknown || u.reason == .excluded) &&
  (actual d).input.evidence.status u.source .refund == u.reason &&
  issue i == some (m.payment,u.reason) &&
  journal (separate d m.payment) == (journal d).filter (fun e => e.id != m.payment)

def SeparateIssue (i : Request) (u : Side) :=
  let d := i.file
  let m := u.label
  References i ∧ Trace.Admissible (chronology d) ∧
  priorMarks d=[m] ∧ m.path=.refund ∧ m.source≠m.payment ∧
  d.events.filter (fun e => e.id==m.source)=[u.source] ∧
  d.events.filter (fun e => e.id==m.payment)=[u.receipt] ∧
  u.source.debt=d.terms.debt ∧
  u.source.fact=.paid d.terms.original d.terms.creditor d.terms.original (DerivedReturn.amount u.source) ∧
  (atEvent u.source).earlier (atEvent u.receipt)=true ∧ Stamped d m u.receipt ∧
  (u.reason=.unknown ∨ u.reason=.excluded) ∧
  (actual d).input.evidence.status u.source .refund=u.reason ∧
  (inspect i).checked=.error (.history (.primary (.recovery m.payment (.condition u.reason)))) ∧
  journal (separate d m.payment)=(journal d).filter (fun e => e.id != m.payment)

theorem check_iff (i u) : check i u=true ↔ SeparateIssue i u := by
  simp only [check,SeparateIssue,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    references_iff,Trace.ordered_iff,stamped_iff,row_iff,issue_iff,and_assoc]

def choose (i : Request) : Option Side := do
  let [m] := priorMarks i.file | none
  let s ← row i.file m.source
  let e ← row i.file m.payment
  let u : Side := ⟨m,s,e,(actual i.file).input.evidence.status s .refund⟩
  if check i u then some u else none

theorem choose_iff (i u) : choose i=some u ↔ SeparateIssue i u := by
  rw [←check_iff]
  constructor
  · unfold choose
    split
    · simp only [bind,Option.bind_eq_some]
      rintro ⟨s,_,e,_,k⟩
      split at k
      · rename_i v; cases k; exact v
      contradiction
    · intro g; contradiction
  · intro g
    have j := (check_iff ..).mp g
    obtain ⟨_,_,marks,_,_,s,e,_,_,_,_,_,c,_⟩ := j
    have a := (row_iff ..).mpr s
    have b := (row_iff ..).mpr e
    rw [choose,marks]
    simp only [a,b,bind,Option.bind,c]
    exact if_pos g

theorem delegate (i u) (ok : choose i=some u) :
    (inspect i).strictAnswers=[] ∧
    u.receipt.id=u.label.payment ∧ u.label.source≠u.label.payment ∧
    (journal i.file).filter (fun e => e.id==u.label.payment)=[u.receipt] ∧
    journal (portion i u.label.payment).file=
      (journal i.file).filter (fun e => e.id != u.label.payment) ∧
    (actual (portion i u.label.payment).file).input.evidence=
      (actual i.file).input.evidence ∧
    (portion i u.label.payment).file.prior.payouts=i.file.prior.payouts ∧
    (portion i u.label.payment).file.book=i.file.book ∧
    (portion i u.label.payment).file.packet=i.file.packet ∧
    (portion i u.label.payment).file.question=i.file.question := by
  obtain ⟨_,_,_,_,ne,_,_,_,_,_,stamp,_,_,err,rest⟩ := (choose_iff ..).mp ok
  refine ⟨?_,stamp.1,ne,?_,rest,rfl,rfl,rfl,rfl,rfl⟩
  · change Integrated.evaluate (actual i.file) strict=_ at err
    simp [inspect,err]
  · rw [←stamp.1]; exact stamp.2.2.2.2.2.1

end Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart
