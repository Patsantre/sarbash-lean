import Dogma.NoticeAwareness



set_option autoImplicit false
set_option maxRecDepth 1500
set_option maxHeartbeats 8000000
namespace Dogma.RefundDoubt.Other
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)

def sameDebtor (f : Frame) (l e : Life.Event) :=
  let d := f.instruction.duty.paid
  (paid d).any fun z =>
    (paid l).any fun t =>
    (paid e).any fun u =>
      d.debt == l.debt && l.debt == e.debt && before d l &&
      z.1 != z.2.1 && z.2.2.1 == z.1 && t.1 == z.1 && t.2.1 == z.2.1 &&
      t.2.2.1 == z.1 && u.1 == z.2.1 && u.2.1 == z.1 && u.2.2.1 == z.1

def SameDebtor (f : Frame) (l e : Life.Event) :=
  let d := f.instruction.duty.paid
  ∃ a b n k h, d.fact = .paid a b a n ∧ l.fact = .paid a b a k ∧
    e.fact = .paid b a a h ∧ d.debt = l.debt ∧ l.debt = e.debt ∧
    before d l = true ∧ a ≠ b

theorem sameDebtor_iff (f l e) : sameDebtor f l e=true ↔ SameDebtor f l e := by
  have any {α : Type} (a : Option α) (p : α → Bool) :
      a.any p = true ↔ ∃ x, a=some x ∧ p x=true := by cases a <;> simp [Option.any]
  simp only [sameDebtor, SameDebtor,any,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]
  constructor
  · rintro ⟨⟨a,b,w,n⟩,r,⟨x,y,u,k⟩,v,⟨c,j,z,h⟩,p,ha,hb,hc,hd,hw,hx,hy,hu,he,hj,hz⟩
    dsimp only at hw hx hy hu he hj hz hd
    subst w x y u c j z
    exact ⟨a,b,n,k,h,(paid_iff ..).mp r,(paid_iff ..).mp v,(paid_iff ..).mp p,ha,hb,hc,hd⟩
  · rintro ⟨a,b,n,k,h,r,v,p,ha,hb,hc,hd⟩
    exact ⟨(a,b,a,n),(paid_iff ..).mpr r,(a,b,a,k),(paid_iff ..).mpr v,
      (b,a,a,h),(paid_iff ..).mpr p,ha,hb,hc,hd,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def qualified (i : Request) (f : Frame) (e : Life.Event) :=
  match authorize f.book.answer.principal i.input.evidence i.input.story.rules e with
  | .ok _ => true
  | .error (.condition g) =>
    match f.stamp with
    | .certified => false
    | .conditional j w => e.id == j && g == w && (w == E.Status.unknown || w == E.Status.excluded)
  | .error _ => false

def Qualified (i : Request) (f : Frame) (e : Life.Event) :=
  let r := authorize f.book.answer.principal i.input.evidence i.input.story.rules e
  (∃ p, r = .ok p) ∨ ∃ w, r = .error (.condition w) ∧
    f.stamp = .conditional e.id w ∧ (w = .unknown ∨ w = .excluded)

theorem qualified_iff (i f e) : qualified i f e=true ↔ Qualified i f e := by
  unfold qualified Qualified
  dsimp only
  cases authorize f.book.answer.principal i.input.evidence i.input.story.rules e with
  | ok => simp
  | error g =>
    cases g <;> simp
    cases f.stamp <;> simp [and_assoc]
    constructor
    · rintro ⟨rfl,rfl,h⟩; exact ⟨rfl,rfl,h⟩
    · rintro ⟨rfl,rfl,h⟩; exact ⟨rfl,rfl,h⟩

def standalone (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) (e : Life.Event) :=
  m.source != q.discharge && m.path == .refund &&
  xs.all (fun x => x.history.e.claim.source != m.source) &&
  (f.book.answer.principal.book.lookup m.source).any (fun l =>
    l.event.id == m.source && sameDebtor f l.event e) && qualified i f e

def Standalone (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) (e : Life.Event) :=
  m.source ≠ q.discharge ∧ m.path = .refund ∧
  (∀ x ∈ xs, x.history.e.claim.source ≠ m.source) ∧
  (∃ l, f.book.answer.principal.book.lookup m.source = some l ∧
    l.event.id = m.source ∧ SameDebtor f l.event e) ∧ Qualified i f e

theorem standalone_iff (i f q xs m e) :
    standalone i f q xs m e=true ↔ Standalone i f q xs m e := by
  unfold standalone Standalone
  cases f.book.answer.principal.book.lookup m.source <;>
    simp [List.all_eq_true,Option.any,sameDebtor_iff,qualified_iff,and_assoc]

def extra (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) :=
  (returns i.input).any fun e =>
    marks i.input.story.rules e == [m] &&
    (item f.book.answer.principal i.input.story.rules e).isSome && standalone i f q xs m e

def Extra (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) :=
  ∃ e ∈ returns i.input, marks i.input.story.rules e = [m] ∧
    (∃ p, Traced f.book.answer.principal i.input.story.rules e p) ∧ Standalone i f q xs m e

theorem extra_iff (i f q xs m) : extra i f q xs m = true ↔ Extra i f q xs m := by
  have val (a : Option Payment) : a.isSome = true ↔ ∃ p, a = some p := by
    cases a <;> simp
  simp only [extra,Extra,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    val,item_iff,standalone_iff,and_assoc]

end Dogma.RefundDoubt.Other
