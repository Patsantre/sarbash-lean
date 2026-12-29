import Dogma.GiftAllocationRead
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 5600000
namespace Dogma.Repeat.Crossed
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense)
open GiftProposal.Partition (Line interval quote)
open ReturnBeforeExpense.PaperTotal (unit enabled visible indexed onSource)
open ReturnBeforeExpense (Version table)
open ReimbursementCost (toSurety verify own Verified)
open ReturnBeforeExpense.TwoReturns (priorMarks)




def ordered (es : List Life.Event) :=
  Trace.ordered (es.map fun e => (⟨e.id,e.debt,atEvent e,e.fact⟩ : Item Life.Fact))

def put (a : Life.Event) : List Life.Event → List Life.Event
  | [] => [a]
  | x::xs => if (atEvent a).earlier (atEvent x) then a::x::xs else x::put a xs

def merge (d : Dossier) :=
  (d.book.rows.map ReimbursementCost.Payment.actual).foldr put d.events

theorem present (e a : Life.Event) (es) : e ∈ put a es ↔ e=a ∨ e ∈ es := by
  induction es with
  | nil => simp [put]
  | cons z zs ih =>
    rw [put]
    split
    · simp
    · simp [ih,or_left_comm]

theorem every (d e) : e ∈ merge d ↔ e ∈ d.events ∨
    ∃ r ∈ d.book.rows, r.actual=e := by
  have rest (es : List Life.Event) : e ∈ es.foldr put d.events ↔ e ∈ d.events ∨ e ∈ es := by
    induction es with
    | nil => simp
    | cons x xs ih => simp [present,ih,or_left_comm]
  simp only [merge,rest,List.mem_map]

def whole (d : Dossier) : Integrated.Request :=
  let a := actual d
  let s := a.base.story
  {a with base:={a.base with story:={s with raw:={s.raw with events:=merge d}}}}

def before (d : Dossier) :=
  d.events.filter (fun e => !toSurety d.terms e)

def direct (d : Dossier) (m : Model.Recourse) (e : Life.Event) :=
  let c := d.terms
  m.payment==e.id && m.path==.refund && e.debt==c.debt &&
  match e.fact with
  | .paid p k a n => p==c.creditor && k==c.surety && a==c.original && decide (0<n)
  | _ => false

def guard (d : Dossier) :=
  ordered d.events && ordered (merge d) &&
  verify d.terms (before d) d.book &&
  d.book.rows.all (fun r => own d.book r && r.wire.payer==d.terms.original) &&
  (d.events.all fun e => !toSurety d.terms e || (priorMarks d).any (fun m => direct d m e)) &&
  (priorMarks d).all (fun m => d.events.any (direct d m)) &&
  (merge d).all (fun e => (atEvent e).through d.packet.asOf) &&
  (d.prior.documents.all fun u => (merge d).all fun e => e.id != u.key && atEvent e != stampOf u)

def Guarded (d : Dossier) :=
  ordered d.events=true ∧ ordered (merge d)=true ∧
  Verified d.terms (before d) d.book ∧
  (∀ r ∈ d.book.rows, own d.book r=true ∧ r.wire.payer=d.terms.original) ∧
  (∀ e ∈ d.events, toSurety d.terms e=false ∨ ∃ m ∈ priorMarks d, direct d m e=true) ∧
  (∀ m ∈ priorMarks d, ∃ e ∈ d.events, direct d m e=true) ∧
  (∀ e ∈ merge d, (atEvent e).through d.packet.asOf=true) ∧
  (∀ u ∈ d.prior.documents, ∀ e ∈ merge d, e.id≠u.key ∧ atEvent e≠stampOf u)

theorem guard_iff (d) : guard d=true ↔ Guarded d := by
  simp only [guard,Guarded,Bool.and_eq_true,ReimbursementCost.verify_iff,
    List.all_eq_true,Bool.or_eq_true,List.any_eq_true,Bool.not_eq_true',
    beq_iff_eq,bne_iff_ne,and_assoc]

theorem direct_iff (d m e) : direct d m e=true ↔
    m.payment=e.id ∧ m.path=.refund ∧ e.debt=d.terms.debt ∧
    ∃ n, e.fact=.paid d.terms.creditor d.terms.surety d.terms.original n ∧ 0<n := by
  cases h : e.fact <;> simp [direct,h,and_assoc]
end Dogma.Repeat.Crossed
