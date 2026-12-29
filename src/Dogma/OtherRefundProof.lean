import Dogma.OtherRefund

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Dogma.RefundDoubt.Other
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)

def checkSide (i : Request) (f : Frame) (q : Question) (xs : List Cell) :=
  match f.stamp with
  | .certified => true
  | .conditional n _ =>
    i.payouts.isEmpty &&
      f.book.answer.receipts.any (fun m => m.payment == n && extra i f q xs m)

def Side (i : Request) (f : Frame) (q : Question) (xs : List Cell) :=
  match f.stamp with
  | .certified => True
  | .conditional n _ =>
    i.payouts=[] ∧ ∃ m ∈ f.book.answer.receipts, m.payment=n ∧ Extra i f q xs m

theorem side_iff (i f q xs) : checkSide i f q xs=true ↔ Side i f q xs := by
  have nil (as : List DerivedReturn.Payout) : as.isEmpty=true ↔ as=[] := by
    cases as <;> simp [List.isEmpty]
  cases h : f.stamp <;> simp [Side,checkSide,h,nil,List.any_eq_true,extra_iff]

def allowed (v : Bases.Reading) (i : Request) (s : Packet)
    (q : Question) (f : Frame) (ys : List Rated) (xs : List Cell) :=
  decide (xs ∈ ((Bases.enumerate v s q f.book (digest s.asOf ys)).toOption.getD [])) &&
    (scope i q f || checkSide i f q xs) &&
    f.book.answer.receipts.all fun m => checkMark i f q xs m || extra i f q xs m

def Allowed (v : Bases.Reading) (i : Request) (s : Packet)
    (q : Question) (f : Frame) (ys : List Rated) (xs : List Cell) :=
  PathOK v s q f.book (digest s.asOf ys) xs ∧
    (Scope i q f ∨ Side i f q xs) ∧
    ∀ m ∈ f.book.answer.receipts, Attributed i f q xs m ∨ Extra i f q xs m

theorem allowed_iff (v i s q f ys xs) :
    allowed v i s q f ys xs=true ↔ Allowed v i s q f ys xs := by
  unfold allowed Allowed
  rw [← Bases.enumerate_iff]
  cases Bases.enumerate v s q f.book (digest s.asOf ys) <;>
    simp [Except.toOption,List.all_eq_true,mark_iff,extra_iff,scope_iff,side_iff,and_assoc]

structure Proven (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) (c : Case) : Prop where
  ready : Ready .separate i s q c.sheet
  whole : full s = true
  letters : Admissible s c.mail
  series : PathOK v s q c.sheet.book (digest s.asOf c.mail) c.costs
  plan : SecondLook.Coherent i c.sheet.book
  range : Scope i q c.sheet ∨ Side i c.sheet q c.costs
  all : ∀ m ∈ c.sheet.book.answer.receipts, Attributed i c.sheet q c.costs m ∨ Extra i c.sheet q c.costs m


variable {v : Bases.Reading} {i : Request} {s : Packet} {q : Question} {c : Case}
  {x : Cell}


theorem includes (h : Fits v i s q c) : Proven v i s q c :=
  ⟨h.ready,h.whole,h.letters,h.series,h.plan,.inl h.range,fun m u => .inl (h.all m u)⟩

namespace Proven
variable (h : Proven v i s q c)

theorem facts :
    c.sheet.book.answer.events = Life.visible i.input.story.raw ∧
    c.sheet.book.answer.receipts = (returns i.input).bind (marks i.input.story.rules) ∧
    c.sheet.book.documents.map Integrated.Entry.document = i.visibleDocs := by
  refine ⟨?_,?_,SecondLook.papers (SecondLook.primary h.ready)⟩ <;>
    have r := h.ready.2.1 <;> cases e : c.sheet.stamp <;> rw [e] at r
  · exact (Revision.accepted r.1.primary).2.2.2.1
  · obtain ⟨_,_,_,_,_,_,eq,_⟩ := r
    rw [eq]; rfl
  · exact ProposalCheck.receipt_list r.1.primary
  · obtain ⟨_,_,_,_,_,_,eq,_⟩ := r
    rw [eq]; rfl

theorem strict_iff :
    Integrated.evaluate i strict = .ok c.sheet.book ↔ c.sheet.stamp = .certified := by
  have r := h.ready.2.1
  cases e : c.sheet.stamp <;> rw [e] at r
  · exact iff_of_true (Integrated.graph.mpr r) rfl
  · simp [r.2.1]


theorem valid {x : Cell} (j : x ∈ c.costs) :
    Valid v s q (digest s.asOf c.mail) x := by
  obtain ⟨_,_,_,all⟩ := h.series
  exact localValid _ _ _ _ _ all x j


theorem conserved (j : EventId) :
    Separate.cash i j .refund + Separate.remainder i c.sheet.book j =
      capacity c.sheet.book.answer.principal j :=
  Separate.identity h.ready.2.1 j

theorem distinct {m : Model.Recourse} (j : Extra i c.sheet q c.costs m)
    {x : Cell} (u : x ∈ c.costs) {t : Model.Recourse} (k : t ∈ x.history.actual.payments) :
    m.source ≠ t.source ∧ m.payment ≠ t.payment := by
  obtain ⟨e,_,mark,_,_,_,diff,_⟩ := j
  have key : m.payment = e.id := by
    have hit : m ∈ marks i.input.story.rules e := by simp [mark]
    exact (beq_iff_eq ..).mp (List.mem_filter.mp hit).2
  obtain ⟨_,_,_,_,_,each⟩ := Bases.source _ _ _ _ _ _ h.series
  obtain ⟨_,_,src⟩ := each x u
  obtain ⟨id,_,unique⟩ := Bases.actual h.ready.2.1 src t k
  have ne : m.source ≠ t.source := by rw [id]; exact Ne.symm (diff x u)
  refine ⟨ne,fun eq => ?_⟩
  rw [←eq,key] at unique
  exact ne (congrArg Model.Recourse.source (List.cons.inj (mark.symm.trans unique)).1)


end Proven

theorem route_iff (h : Proven v i s q c) (j : x ∈ c.costs) (p : Path) :
    p ∈ routes s q c x ↔ ∀ y ∈ group q c x, Entitled v s q c.mail y p := by
  obtain ⟨a,b⟩ := grouped q j
  have ne : group q c x ≠ [] := fun e => by rw [e] at a; contradiction
  rw [routes,ways_iff,and_iff_right ne]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro m
  obtain ⟨r,t⟩ := criteria h.letters (h.valid (b y m))
  unfold Can Entitled
  rw [r,t]


theorem position_iff (h : Proven v i s q c) (j : x ∈ c.costs) (a : Position) :
    position s q c x = a ↔ Matches v s q c x a := by
  have le := (once (h.valid j)).1
  rw [Matches,← route_iff h j,← route_iff h j]
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,Nat.add_sub_of_le le,by simp [position],by simp [position]⟩
  · obtain ⟨k,n,t,u,r,g,b⟩ := a
    dsimp only
    rintro ⟨rfl,rfl,rfl,rfl,e,f,w⟩
    have l : x.history.e.claim.limit - x.history.actual.paid = r := by
      rw [←e,Nat.add_sub_cancel_left]
    have k1 : decide (.refund ∈ routes s q c x) = g :=
      Bool.eq_iff_iff.mpr (by simpa using f.symm)
    have k2 : decide (.repeatRegress ∈ routes s q c x) = b :=
      Bool.eq_iff_iff.mpr (by simpa using w.symm)
    simp only [position,k1,k2,Case.line,l]
    rfl


end Dogma.RefundDoubt.Other
