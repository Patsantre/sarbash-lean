import Dogma.RefundDoubtChoice





set_option autoImplicit false
namespace Dogma.RefundDoubt.IndependentFacts
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)

def prior (a b : Cell) :=
  before a.history.e.second b.history.e.second &&
    (!a.facts.otherKnowledge || b.facts.otherKnowledge)

def Earlier (a b : Cell) :=
  before a.history.e.second b.history.e.second = true ∧
    (a.facts.otherKnowledge = true → b.facts.otherKnowledge = true)

theorem prior_iff (a b) : prior a b = true ↔ Earlier a b := by
  cases x : a.facts.otherKnowledge <;> simp [prior,Earlier,x]

def initial (v s q l) (h : Common.History) := (worlds h.e.file).map (make v s q l h)


def possibilities (v : Bases.Reading) (s : Packet) (q : Question) (l : Pair.Letter) :
    List Common.History → List (List Cell)
  | [] => [[]]
  | h::hs =>
    let tails := possibilities v s q l hs
    (initial v s q l h).bind fun x =>
      (tails.filter (fun t => t.all (prior x))).map (List.cons x)

def Described (v s q l) (x : Cell) :=
  Extends x.history.e.file x.facts ∧
    Initial v q.plan.notice x.facts x.prima ∧
    decision x.history q.plan x.facts (useRights s q l x) = x.consequence

theorem initial_iff (v s q l h x) :
    x ∈ initial v s q l h ↔ x.history = h ∧ Described v s q l x := by
  simp only [initial,List.mem_map,worlds_iff]
  constructor
  · rintro ⟨u,k,rfl⟩
    exact ⟨rfl,k,(basic_iff ..).mp rfl,rfl⟩
  obtain ⟨x,w,p,r⟩ := x
  rintro ⟨rfl,a,b,c⟩
  have k := (basic_iff ..).mpr b
  change basic v q.plan.notice w = p at k
  subst p
  change decision x q.plan w (narrow (gate s q l) (basic v q.plan.notice w)) = r at c
  subst r
  exact ⟨w,a,rfl⟩

inductive Together (v : Bases.Reading) (s : Packet) (q : Question) (l : Pair.Letter) :
    List Cell → Prop where
  | nil : Together v s q l []
  | cons {x xs} : Described v s q l x → (∀ y ∈ xs, Earlier x y) →
      Together v s q l xs → Together v s q l (x::xs)

theorem possibilities_iff (v s q l hs xs) :
    xs ∈ possibilities v s q l hs ↔ xs.map Cell.history = hs ∧ Together v s q l xs := by
  induction hs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => ⟨rfl,.nil⟩,fun _ => .head _⟩
    | cons => simp [possibilities]
  | cons h hs ih =>
    rw [possibilities]
    simp only [Dogma.Joint.collect,List.mem_map,List.mem_filter,List.all_eq_true,
      prior_iff,initial_iff,ih]
    constructor
    · rintro ⟨a,⟨u,r⟩,us,⟨⟨j,w⟩,g⟩,rfl⟩
      exact ⟨by simp [u,j],.cons r g w⟩
    rintro ⟨eq,c⟩
    cases c with
    | nil => cases eq
    | @cons a us r g w =>
      obtain ⟨u,j⟩ := List.cons.inj eq
      exact ⟨a,⟨u,r⟩,us,⟨⟨j,w⟩,g⟩,rfl⟩

theorem include_joint {v s q l xs} (u : Bases.Joint v s q l xs) :
    Together v s q l xs := by
  induction u with
  | nil => exact .nil
  | cons valid previous _ ih =>
    refine .cons ⟨valid.2.1,valid.2.2.1,((decision_iff ..).mpr valid.2.2.2).1⟩ ?_ ih
    intro y m
    have h := previous y m
    exact ⟨h.1,h.2.1⟩

def priorCases (v : Bases.Reading) (s : Packet) (q : Question) (f : Frame)
    (ys : List Rated) :=
  let l := digest s.asOf ys
  ((Series.inspect f.book (form q l)).map (possibilities v s q l)).toOption.getD []

def Possible (v : Bases.Reading) (s : Packet) (q : Question) (f : Frame)
    (ys : List Rated) (xs : List Cell) :=
  let l := digest s.asOf ys
  ∃ hs, Series.inspect f.book (form q l) = .ok hs ∧
    xs.map Cell.history = hs ∧ Together v s q l xs

theorem priorCases_iff (v s q f ys xs) :
    xs ∈ priorCases v s q f ys ↔ Possible v s q f ys xs := by
  simp only [priorCases,Possible]
  cases Series.inspect f.book (form q (digest s.asOf ys)) <;>
    simp [Except.map,Except.toOption,possibilities_iff]

def confirmed (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) (f : Frame)
    (ys : List Rated) :=
  ((Bases.enumerate v s q f.book (digest s.asOf ys)).toOption.getD []).filter
    (fun xs => f.book.answer.receipts.all (checkMark i f q xs))

def Eligible (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) (f : Frame)
    (ys : List Rated) (xs : List Cell) :=
  PathOK v s q f.book (digest s.asOf ys) xs ∧
    ∀ m ∈ f.book.answer.receipts, Attributed i f q xs m

theorem confirmed_iff (v i s q f ys xs) :
    xs ∈ confirmed v i s q f ys ↔ Eligible v i s q f ys xs := atMail_iff ..

theorem subset {v i s q f ys xs} (h : xs ∈ confirmed v i s q f ys) :
    xs ∈ priorCases v s q f ys := by
  obtain ⟨⟨hs,k,j,u⟩,_⟩ := (confirmed_iff ..).mp h
  exact (priorCases_iff ..).mpr ⟨hs,k,j,include_joint u⟩

end Dogma.RefundDoubt.IndependentFacts
