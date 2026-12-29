import Dogma.LinkedReasons



set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12500000
namespace Dogma.RefundDoubt.Other.Linked.LocalReasons
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)

def disputed (i : Request) (f : Frame) (e : Life.Event) :=
  match authorize f.book.answer.principal i.input.evidence i.input.story.rules e with
  | .error (.condition w) => w == E.Status.unknown || w == E.Status.excluded
  | _ => false

def Disputed (i : Request) (f : Frame) (e : Life.Event) :=
  ∃ w, authorize f.book.answer.principal i.input.evidence i.input.story.rules e =
    .error (.condition w) ∧ (w=.unknown ∨ w=.excluded)

theorem disputed_iff (i f e) : disputed i f e = true ↔ Disputed i f e := by
  unfold disputed Disputed
  cases authorize f.book.answer.principal i.input.evidence i.input.story.rules e with
  | ok => simp
  | error g => cases g <;> simp

def separateAct (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) (e : Life.Event) :=
  m.source != q.discharge && m.path == .refund &&
  xs.all (fun x => x.history.e.claim.source != m.source) &&
  (f.book.answer.principal.book.lookup m.source).any (fun l =>
    l.event.id == m.source && sameDebtor f l.event e) && disputed i f e

def Own (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) (e : Life.Event) :=
  m.source ≠ q.discharge ∧ m.path = .refund ∧
  (∀ x ∈ xs, x.history.e.claim.source ≠ m.source) ∧
  (∃ l, f.book.answer.principal.book.lookup m.source = some l ∧
    l.event.id = m.source ∧ SameDebtor f l.event e) ∧ Disputed i f e

theorem separate_iff (i f q xs m e) :
    separateAct i f q xs m e = true ↔ Own i f q xs m e := by
  unfold separateAct Own
  cases f.book.answer.principal.book.lookup m.source <;>
    simp [List.all_eq_true,Option.any,sameDebtor_iff,disputed_iff,and_assoc]

def otherReturn (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) :=
  (returns i.input).any fun e =>
    marks i.input.story.rules e == [m] &&
    (item f.book.answer.principal i.input.story.rules e).isSome && separateAct i f q xs m e

def OtherReturn (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) :=
  ∃ e ∈ returns i.input, marks i.input.story.rules e = [m] ∧
    (∃ p, Traced f.book.answer.principal i.input.story.rules e p) ∧ Own i f q xs m e

theorem otherReturn_iff (i f q xs m) : otherReturn i f q xs m = true ↔ OtherReturn i f q xs m := by
  have val (a : Option Payment) : a.isSome = true ↔ ∃ p, a = some p := by
    cases a <;> simp
  simp only [otherReturn,OtherReturn,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    val,item_iff,separate_iff,and_assoc]

theorem ofSibling {i f q xs m} (h : Sibling i f q xs m) : OtherReturn i f q xs m := by
  obtain ⟨e,a,b,c,d,k,l,r,w,auth,_,_,_,status,_⟩ := h
  exact ⟨e,a,b,c,d,k,l,r,w,auth,status⟩

def hasDenial (f : Frame) :=
  match f.stamp with
  | .certified => false
  | .conditional _ _ => true

def HasDenial (f : Frame) := ∃ j w, f.stamp = .conditional j w

theorem denial_iff (f) : hasDenial f=true ↔ HasDenial f := by
  cases h : f.stamp <;> simp [hasDenial,HasDenial,h]

def literal (mode : Mode) (i : Request) (s : Packet) (q : Question) (c : Case)
    (m : Model.Recourse) :=
  mode == Mode.compareLiteral && q.plan.notice == Repeat.Reading.mk .delivery .literal &&
  i.payouts.isEmpty && m.path == Path.repeatRegress && m.source != q.discharge &&
  hasDenial c.sheet && bad i c.sheet m &&
  c.costs.any (used s q c m)

def Literal (mode : Mode) (i : Request) (s : Packet) (q : Question) (c : Case)
    (m : Model.Recourse) :=
  mode = .compareLiteral ∧ q.plan.notice = ⟨.delivery,.literal⟩ ∧
  i.payouts = [] ∧ m.path = .repeatRegress ∧ m.source ≠ q.discharge ∧
  HasDenial c.sheet ∧ Excluded i c.sheet m ∧
  ∃ x ∈ c.costs, Used s q c m x

theorem literal_iff (mode i s q c m) :
    literal mode i s q c m=true ↔ Literal mode i s q c m := by
  have nil (a : List DerivedReturn.Payout) : a.isEmpty=true ↔ a=[] := by
    cases a <;> simp [List.isEmpty]
  simp only [literal,Literal,Bool.and_eq_true,nil,beq_iff_eq,bne_iff_ne,bad_iff,denial_iff,
    List.any_eq_true,used_iff,and_assoc]

theorem ofOpinion {mode i s q c m} (h : Opinion mode i s q c m) :
    Literal mode i s q c m := by
  obtain ⟨a,b,d,g,k,u,w⟩ := h
  exact ⟨a,b,d,g,k,⟨_,_,u⟩,w⟩

theorem otherReason {i f q xs m} (h : OtherReturn i f q xs m) :
    ∃ e : Life.Event, ∃ w, m.payment=e.id ∧ (w=.unknown ∨ w=.excluded) ∧
      (e,[m],.error (.condition w)) ∈ reasons i f ∧ m.path=.refund ∧ m.source≠q.discharge ∧
      ∀ x ∈ xs, x.history.e.claim.source ≠ m.source := by
  obtain ⟨e,a,b,_,k,d,l,_,w,r,status⟩ := h
  have hit : m ∈ marks i.input.story.rules e := by simp [b]
  exact ⟨e,w,(beq_iff_eq ..).mp (List.mem_filter.mp hit).2,status,
    (reason_iff ..).mpr ⟨a,b,r⟩,d,k,l⟩

theorem literalReason {mode i s q c m} (h : Literal mode i s q c m)
    (r : Ready .separate i s q c.sheet) :
    ∃ j w, ∃ e : Life.Event, m.payment=e.id ∧
      Integrated.evaluate i strict = .error (.history (.primary (.recovery j (.condition w)))) ∧
      (e,[m],.error (.condition .excluded)) ∈ reasons i c.sheet ∧
      mode=.compareLiteral ∧ (∃ x ∈ c.costs, Used s q c m x) := by
  obtain ⟨a,_,_,_,_,⟨j,w,g⟩,⟨e,p,x,_,y⟩,k⟩ := h
  have hit : m ∈ marks i.input.story.rules e := by simp [x]
  have t := r.2.1
  rw [g] at t
  exact ⟨j,w,e,(beq_iff_eq ..).mp (List.mem_filter.mp hit).2,t.2.1,
    (reason_iff ..).mpr ⟨p,x,y⟩,a,k⟩

end Dogma.RefundDoubt.Other.Linked.LocalReasons
