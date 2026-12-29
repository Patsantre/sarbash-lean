import Dogma.SeparateReasons
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12500000
namespace Dogma.RefundDoubt.Other.Linked.LocalReasons
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)

def allowed (mode : Mode) (v : Bases.Reading) (i : Request) (s : Packet)
    (q : Question) (f : Frame) (ys : List Rated) (xs : List Cell) :=
  let alt := compare mode i s q ⟨f,ys,xs⟩
  decide (xs ∈ ((Bases.enumerate v s q f.book (digest s.asOf ys)).toOption.getD [])) &&
    (scope i q f || checkSide i f q xs || f.book.answer.receipts.any alt) &&
    f.book.answer.receipts.all fun m =>
      checkMark i f q xs m || extra i f q xs m || otherReturn i f q xs m || literal mode i s q ⟨f,ys,xs⟩ m

def Allowed (mode : Mode) (v : Bases.Reading) (i : Request) (s : Packet)
    (q : Question) (f : Frame) (ys : List Rated) (xs : List Cell) :=
  PathOK v s q f.book (digest s.asOf ys) xs ∧
    (Scope i q f ∨ Side i f q xs ∨ ∃ m ∈ f.book.answer.receipts,
       Opinion mode i s q ⟨f,ys,xs⟩ m) ∧
    ∀ m ∈ f.book.answer.receipts, Attributed i f q xs m ∨ Extra i f q xs m ∨
      OtherReturn i f q xs m ∨ Literal mode i s q ⟨f,ys,xs⟩ m

theorem allowed_iff (mode v i s q f ys xs) :
    allowed mode v i s q f ys xs=true ↔ Allowed mode v i s q f ys xs := by
  unfold allowed Allowed
  rw [← Bases.enumerate_iff]
  cases Bases.enumerate v s q f.book (digest s.asOf ys) <;>
    simp [Except.toOption,List.all_eq_true,List.any_eq_true,mark_iff,extra_iff,
      otherReturn_iff,literal_iff,compare_iff,scope_iff,side_iff,and_assoc,or_assoc]

theorem extendsLinked {mode v i s q f ys xs} (h : Linked.Allowed mode v i s q f ys xs) :
    Allowed mode v i s q f ys xs := by
  refine ⟨h.1,h.2.1,fun m k => ?_⟩
  rcases h.2.2 m k with r|r|r|r
  · exact .inl r
  · exact .inr (.inl r)
  · exact .inr (.inr (.inl (ofSibling r)))
  · exact .inr (.inr (.inr (ofOpinion r)))


theorem firstGate {mode v i s q f ys xs} (h : Allowed mode v i s q f ys xs) :
    Scope i q f ∨ Side i f q xs ∨ ∃ m ∈ f.book.answer.receipts,
      Opinion mode i s q ⟨f,ys,xs⟩ m := h.2.1

structure Proven (mode : Mode) (v : Bases.Reading) (i : Request) (s : Packet)
    (q : Question) (c : Case) : Prop where
  ready : Ready .separate i s q c.sheet
  whole : full s = true
  letters : Admissible s c.mail
  plan : SecondLook.Coherent i c.sheet.book
  allowed : Allowed mode v i s q c.sheet c.mail c.costs

variable {mode : Mode} {v : Bases.Reading} {i : Request} {s : Packet} {q : Question} {c : Case}
  {x : Cell}

namespace Proven
variable (h : Proven mode v i s q c)

theorem series : PathOK v s q c.sheet.book (digest s.asOf c.mail) c.costs := h.allowed.1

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

theorem distinct {m : Model.Recourse} (j : OtherReturn i c.sheet q c.costs m)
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

theorem route_iff (h : Proven mode v i s q c) (j : x ∈ c.costs) (p : Path) :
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


theorem position_iff (h : Proven mode v i s q c) (j : x ∈ c.costs) (a : Position) :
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



end Dogma.RefundDoubt.Other.Linked.LocalReasons
