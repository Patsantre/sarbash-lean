import Dogma.InboxBases
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)



structure Cell where
  history : Common.History
  facts : Facts
  prima : Rights
  consequence : Consequence
  deriving Repr, DecidableEq

def useRights (s : Packet) (q : Question) (l : Pair.Letter) (x : Cell) :=
  narrow (gate s q l) x.prima

def make (v : Reading) (s : Packet) (q : Question) (l : Pair.Letter)
    (h : Common.History) (w : Facts) :=
  let p := basic v q.plan.notice w
  Cell.mk h w p (decision h q.plan w (narrow (gate s q l) p))

def Valid (v : Reading) (s : Packet) (q : Question) (l : Pair.Letter) (x : Cell) :=
  x.history.e.act≠.conflict ∧ Extends x.history.e.file x.facts ∧
  Initial v q.plan.notice x.facts x.prima ∧
  Agrees x.history q.plan x.facts (useRights s q l x) x.consequence

def candidates (v s q l) (h : Common.History) :=
  if h.e.act=.conflict then [] else
  ((worlds h.e.file).map (make v s q l h)).filter fun a =>
    a.consequence != .regular .incompatible

theorem candidates_iff (v s q l h a) :
    a ∈ candidates v s q l h ↔ a.history=h ∧ Valid v s q l a := by
  by_cases e : h.e.act=.conflict
  · simp only [candidates,if_pos e,List.not_mem_nil,false_iff]
    rintro ⟨rfl,k,_⟩;contradiction
  · simp only [candidates,if_neg e,List.mem_filter,List.mem_map,worlds_iff,bne_iff_ne]
    constructor
    · rintro ⟨⟨w,g,rfl⟩,j⟩
      exact ⟨rfl,e,g,(basic_iff ..).mp rfl,(decision_iff ..).mp ⟨rfl,j⟩⟩
    · obtain ⟨x,w,p,o⟩ := a
      rintro ⟨rfl,_,g,p0,h0⟩
      have j := (basic_iff ..).mpr p0
      obtain ⟨u,z⟩ := (decision_iff ..).mpr h0
      change basic v q.plan.notice w=p at j
      subst p
      change decision x q.plan w (narrow (gate s q l) (basic v q.plan.notice w))=o at u
      subst o
      exact ⟨⟨w,g,rfl⟩,z⟩




def previousRow (x : Cell) : Series.Entry :=
  ⟨x.history,⟨x.facts,x.prima,match x.consequence with
    | .regular o => o
    | .retention => .unproved⟩⟩

def follows (q l) (x y : Cell) :=
  Series.follows (form q l) (previousRow x) (previousRow y)

def Before (q l) (x y : Cell) :=
  Series.Agrees (form q l) (previousRow x) (previousRow y)

theorem before_iff (q l x y) : follows q l x y=true ↔ Before q l x y :=
  Series.follows_iff ..

inductive Joint (v : Reading) (s : Packet) (q : Question) (l : Pair.Letter) : List Cell → Prop where
  | nil : Joint v s q l []
  | cons {a xs} : Valid v s q l a → (∀ b ∈ xs, Before q l a b) →
      Joint v s q l xs → Joint v s q l (a::xs)

def choose (v : Reading) (s : Packet) (q : Question) (l : Pair.Letter) : List Common.History → List (List Cell)
  | [] => [[]]
  | h::hs =>
    let tails := choose v s q l hs
    (candidates v s q l h).bind fun a =>
      (tails.filter fun t => t.all (follows q l a)).map (List.cons a)

theorem choose_iff (v s q l hs xs) :
    xs ∈ choose v s q l hs ↔ xs.map Cell.history=hs ∧ Joint v s q l xs := by
  induction hs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => ⟨rfl,.nil⟩,fun _ => .head _⟩
    | cons => simp [choose]
  | cons h hs ih =>
    rw [choose]
    simp only [Dogma.Joint.collect,List.mem_map,List.mem_filter,List.all_eq_true,before_iff,candidates_iff,ih]
    constructor
    · rintro ⟨a,⟨u,r⟩,us,⟨⟨j,w⟩,g⟩,rfl⟩
      exact ⟨by simp [u,j],.cons r g w⟩
    rintro ⟨eq,c⟩
    cases c with
    | nil => cases eq
    | @cons a us r g w =>
      obtain ⟨u,j⟩ := List.cons.inj eq
      exact ⟨a,⟨u,r⟩,us,⟨⟨j,w⟩,g⟩,rfl⟩

theorem localValid (v s q l xs) (h : Joint v s q l xs) (a) (m : a ∈ xs) : Valid v s q l a := by
  induction h with
  | nil => contradiction
  | cons j _ _ ih => rcases List.mem_cons.mp m with rfl|p;exact j;exact ih p

theorem relative (v s q l xs) (h : Joint v s q l xs) (a b) (p : a ∈ xs) (j : b ∈ xs) :
    a=b ∨ Before q l a b ∨ Before q l b a := by
  induction h with
  | nil => contradiction
  | cons _ g _ ih =>
    rcases List.mem_cons.mp p with rfl|x <;> rcases List.mem_cons.mp j with rfl|y
    · exact .inl rfl
    · exact .inr (.inl (g _ y))
    · exact .inr (.inr (g _ x))
    · exact ih x y

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
