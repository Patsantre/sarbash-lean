import Dogma.SeparateAnswers
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

namespace Dogma.RefundDoubt
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)






def status (i : Request) (f : Frame) :=
  i.input.evidence.status f.instruction.duty.paid .refund



def scope (i : Request) (q : Question) (f : Frame) : Bool :=
  match f.stamp with
  | .certified => true
  | .conditional n w =>
    i.payouts.isEmpty && (w == .unknown || w == .excluded) && w == status i f &&
      decide (Model.Recourse.mk n q.discharge .refund ∈ f.book.answer.receipts)

def Scope (i : Request) (q : Question) (f : Frame) : Prop :=
  match f.stamp with
  | .certified => True
  | .conditional n w =>
    i.payouts = [] ∧ (w = .unknown ∨ w = .excluded) ∧ w = status i f ∧
      Model.Recourse.mk n q.discharge .refund ∈ f.book.answer.receipts

theorem scope_iff (i q f) : scope i q f = true ↔ Scope i q f := by
  have nil (xs : List DerivedReturn.Payout) : xs.isEmpty = true ↔ xs = [] := by
    cases xs <;> simp [List.isEmpty]
  cases h : f.stamp <;> simp [Scope,scope,h,nil,and_assoc]



def allow (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) (e : Life.Event) : Bool :=
  let r := authorize f.book.answer.principal i.input.evidence i.input.story.rules e
  if m.source = q.discharge then
    m.path == .refund && xs.all (fun x => x.history.e.claim.source != m.source) &&
      match f.stamp with
      | .certified => status i f == .supported && r.toOption.isSome
      | .conditional _ w =>
        match r with
        | .error (.condition g) => g == w
        | _ => false
  else Separate.inside xs m && r.toOption.isSome

def Authority (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) (e : Life.Event) : Prop :=
  let r := authorize f.book.answer.principal i.input.evidence i.input.story.rules e
  if m.source = q.discharge then
    m.path = .refund ∧ (∀ x ∈ xs, x.history.e.claim.source ≠ m.source) ∧
      match f.stamp with
      | .certified => status i f = .supported ∧ ∃ p, r = .ok p
      | .conditional _ w => r = .error (.condition w)
  else (∃ x ∈ xs, m ∈ x.history.actual.payments) ∧ ∃ p, r = .ok p

theorem allow_iff (i f q xs m e) :
    allow i f q xs m e = true ↔ Authority i f q xs m e := by
  unfold allow Authority
  dsimp only
  generalize authorize _ _ _ _ = r
  split
  · cases f.stamp <;> cases r with
    | ok => simp [Except.toOption,List.all_eq_true,and_assoc]
    | error a => cases a <;> simp [Except.toOption,List.all_eq_true,and_assoc]
  · cases r <;> simp [Separate.inside,List.any_eq_true,Except.toOption]

def checkMark (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) :=
  (returns i.input).any fun e =>
    marks i.input.story.rules e == [m] &&
    (item f.book.answer.principal i.input.story.rules e).isSome && allow i f q xs m e

def Attributed (i : Request) (f : Frame) (q : Question) (xs : List Cell)
    (m : Model.Recourse) :=
  ∃ e ∈ returns i.input, marks i.input.story.rules e = [m] ∧
    (∃ p, Traced f.book.answer.principal i.input.story.rules e p) ∧ Authority i f q xs m e

theorem mark_iff (i f q xs m) :
    checkMark i f q xs m = true ↔ Attributed i f q xs m := by
  have val (a : Option Payment) : a.isSome = true ↔ ∃ p, a = some p := by
    cases a <;> simp
  simp only [checkMark,Attributed,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    val,item_iff,allow_iff,and_assoc]

structure Case where
  sheet : Frame
  mail : List Rated
  costs : List Cell

def atMail (v : Bases.Reading) (i : Request) (s : Packet) (q : Question)
    (f : Frame) (ys : List Rated) :=
  let trials := (Bases.enumerate v s q f.book (digest s.asOf ys)).toOption.getD []
  (trials.filter (fun xs => f.book.answer.receipts.all (checkMark i f q xs))).map
    (fun xs => Case.mk f ys xs)

structure Audit where
  original : Request
  strictResult : Except Integrated.Error Integrated.Report
  sheet : Option Frame
  cases : List Case


def inspect (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) : Audit :=
  let sheet := frame .separate i s q
  ⟨i,Integrated.evaluate i strict,sheet,
    match sheet with
    | none => []
    | some f => if full s && f.book.planIssues.isEmpty && scope i q f
      then (options s).bind (atMail v i s q f) else []⟩

theorem unchanged (v i s q) :
    (inspect v i s q).original = i ∧
    (inspect v i s q).strictResult = Integrated.evaluate i strict ∧
    (inspect v i s q).original.input.story.raw.events = i.input.story.raw.events ∧
    (inspect v i s q).original.documents = i.documents := ⟨rfl,rfl,rfl,rfl⟩

structure Fits (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) (c : Case) : Prop where
  ready : Ready .separate i s q c.sheet
  whole : full s = true
  letters : Admissible s c.mail
  series : PathOK v s q c.sheet.book (digest s.asOf c.mail) c.costs
  plan : SecondLook.Coherent i c.sheet.book
  range : Scope i q c.sheet
  all : ∀ m ∈ c.sheet.book.answer.receipts, Attributed i c.sheet q c.costs m

theorem atMail_iff (v i s q f ys xs) :
    xs ∈ ((Bases.enumerate v s q f.book (digest s.asOf ys)).toOption.getD []).filter
      (fun t => f.book.answer.receipts.all (checkMark i f q t)) ↔
    PathOK v s q f.book (digest s.asOf ys) xs ∧
    ∀ m ∈ f.book.answer.receipts, Attributed i f q xs m := by
  rw [List.mem_filter,← Bases.enumerate_iff]
  cases Bases.enumerate v s q f.book (digest s.asOf ys) <;>
    simp [Except.toOption,List.all_eq_true,mark_iff]

theorem inspect_iff (v i s q c) :
    c ∈ (inspect v i s q).cases ↔ Fits v i s q c := by
  obtain ⟨f,ys,xs⟩ := c
  have nil (a : List PlanCheck.Issue) : a.isEmpty = true ↔ a = [] := by
    cases a <;> simp [List.isEmpty]
  constructor
  · simp only [inspect]
    cases t : frame .separate i s q with
    | none => simp
    | some g =>
      dsimp only
      split
      · next h =>
        simp only [Bool.and_eq_true,nil,scope_iff] at h
        intro mem
        obtain ⟨u,b,d⟩ := Dogma.Joint.collect.mp mem
        obtain ⟨w,k,j⟩ := List.mem_map.mp d
        obtain ⟨rfl,rfl,rfl⟩ := Case.mk.inj j
        have a := (frame_iff ..).mp t
        have p := (atMail_iff ..).mp k
        exact ⟨a,h.1.1,(options_iff ..).mp b,p.1,
          (SecondLook.plan (SecondLook.primary a)).mp h.1.2,h.2,p.2⟩
      · simp
  · rintro ⟨a,b,d,k,l,m,n⟩
    have g := (frame_iff ..).mpr a
    have t := (SecondLook.plan (SecondLook.primary a)).mpr l
    have r := (scope_iff ..).mpr m
    simp only [inspect]
    dsimp only at g t r d k n
    rw [g]
    simp only [b,t,r,List.isEmpty,Bool.and_self,if_true]
    exact Dogma.Joint.collect.mpr ⟨ys,(options_iff ..).mpr d,
      List.mem_map.mpr ⟨xs,(atMail_iff ..).mpr ⟨k,n⟩,rfl⟩⟩

end Dogma.RefundDoubt
