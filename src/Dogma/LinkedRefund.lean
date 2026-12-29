import Dogma.OtherRefundTable




set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12500000
namespace Dogma.RefundDoubt.Other.Linked
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)

def sameIssue (f : Frame) (m : Model.Recourse) (w : E.Status) :=
  match f.stamp with
  | .certified => false
  | .conditional j a =>
    j != m.payment && w == a && (w == E.Status.unknown || w == E.Status.excluded) &&
    decide (Model.Recourse.mk j m.source .refund ∈ f.book.answer.receipts)

def First (f : Frame) (m : Model.Recourse) (w : E.Status) :=
  ∃ j, f.stamp = .conditional j w ∧ j ≠ m.payment ∧
    (w=.unknown ∨ w=.excluded) ∧ Model.Recourse.mk j m.source .refund ∈ f.book.answer.receipts

theorem same_iff (f m w) : sameIssue f m w = true ↔ First f m w := by
  cases h : f.stamp <;> simp [sameIssue,First,h,and_assoc,eq_comm (a:=w)]
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨b,a,c,d⟩

def disputed (i : Request) (f : Frame) (m : Model.Recourse) (e : Life.Event) :=
  match authorize f.book.answer.principal i.input.evidence i.input.story.rules e with
  | .error (.condition w) => sameIssue f m w
  | _ => false

def Disputed (i : Request) (f : Frame) (m : Model.Recourse) (e : Life.Event) :=
  ∃ w, authorize f.book.answer.principal i.input.evidence i.input.story.rules e =
    .error (.condition w) ∧ First f m w

theorem disputed_iff (i f m e) : disputed i f m e = true ↔ Disputed i f m e := by
  unfold disputed Disputed
  cases authorize f.book.answer.principal i.input.evidence i.input.story.rules e with
  | ok => simp
  | error g => cases g <;> simp [same_iff]

def separateAct (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) (e : Life.Event) :=
  m.source != q.discharge && m.path == .refund &&
  xs.all (fun x => x.history.e.claim.source != m.source) &&
  (f.book.answer.principal.book.lookup m.source).any (fun l =>
    l.event.id == m.source && sameDebtor f l.event e) && disputed i f m e

def Own (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) (e : Life.Event) :=
  m.source ≠ q.discharge ∧ m.path = .refund ∧
  (∀ x ∈ xs, x.history.e.claim.source ≠ m.source) ∧
  (∃ l, f.book.answer.principal.book.lookup m.source = some l ∧
    l.event.id = m.source ∧ SameDebtor f l.event e) ∧ Disputed i f m e

theorem separate_iff (i f q xs m e) :
    separateAct i f q xs m e = true ↔ Own i f q xs m e := by
  unfold separateAct Own
  cases f.book.answer.principal.book.lookup m.source <;>
    simp [List.all_eq_true,Option.any,sameDebtor_iff,disputed_iff,and_assoc]

def sibling (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) :=
  (returns i.input).any fun e =>
    marks i.input.story.rules e == [m] &&
    (item f.book.answer.principal i.input.story.rules e).isSome && separateAct i f q xs m e

def Sibling (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) :=
  ∃ e ∈ returns i.input, marks i.input.story.rules e = [m] ∧
    (∃ p, Traced f.book.answer.principal i.input.story.rules e p) ∧ Own i f q xs m e

theorem sibling_iff (i f q xs m) : sibling i f q xs m = true ↔ Sibling i f q xs m := by
  have val (a : Option Payment) : a.isSome = true ↔ ∃ p, a = some p := by
    cases a <;> simp
  simp only [sibling,Sibling,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    val,item_iff,separate_iff,and_assoc]


theorem statuses {i f q xs m s} (h : Sibling i f q xs m) (r : Ready .separate i s q f) :
    ∃ j w, ∃ e : Life.Event, j ≠ m.payment ∧ m.payment = e.id ∧ f.stamp = .conditional j w ∧
    Integrated.evaluate i strict=.error (.history (.primary (.recovery j (.condition w)))) ∧
    authorize f.book.answer.principal i.input.evidence i.input.story.rules e =
      .error (.condition w) ∧ (w=.unknown ∨ w=.excluded) ∧
    Model.Recourse.mk j m.source .refund ∈ f.book.answer.receipts ∧ m.path=.refund := by
  obtain ⟨e,_,u,_,_,p,_,_,w,a,j,g,n,c,k⟩ := h
  have x := r.2.1
  rw [g] at x
  have key : m.payment=e.id := by
    have hit : m ∈ marks i.input.story.rules e := by simp [u]
    exact (beq_iff_eq ..).mp (List.mem_filter.mp hit).2
  exact ⟨j,w,e,n,key,g,x.2.1,a,c,k,p⟩

end Dogma.RefundDoubt.Other.Linked
