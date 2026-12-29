import Dogma.SeriesOfCosts
set_option autoImplicit false
namespace Dogma.Repeat.Common.Series
open Life Life.Ledger Mixed Revision Integrated
structure Entry where
  history : History
  row : Row
  deriving Repr, DecidableEq

def picked (f : File) (a : Entry) := a.history.pick f.plan.election
def follows (f : File) (a b : Entry) :=
  before a.history.e.second b.history.e.second &&
    (!a.row.facts.otherKnowledge || b.row.facts.otherKnowledge) &&
    Pair.accepts f.unit (picked f a) (picked f b)

def Agrees (f : File) (a b : Entry) :=
  before a.history.e.second b.history.e.second=true ∧
  (a.row.facts.otherKnowledge=true → b.row.facts.otherKnowledge=true) ∧
  (f.unit=.together → ∀ i j, picked f a=some i → picked f b=some j → i=j)

theorem follows_iff (f a b) : follows f a b=true ↔ Agrees f a b := by
  have imp (i j : Bool) : ((!i) || j)=true ↔ (i=true → j=true) := by cases i <;> cases j <;> decide
  simp only [follows,Agrees,Bool.and_eq_true,Pair.accepts_iff,imp,and_assoc]



def Valid (f : File) (a : Entry) :=
  let h := a.history
  let x := a.row
  h.e.act≠.conflict ∧ Extends h.e.file x.facts ∧ MayClaim f.plan.notice x.facts x.rights ∧
  assess h f.plan x.rights=x.result ∧ x.result≠.incompatible

def options (f : File) (h : History) :=
  ((rows h f.plan).filter (fun x => x.result != .incompatible)).map (fun x => Entry.mk h x)

theorem options_iff (f h a) :
    a ∈ options f h ↔ a.history=h ∧ Valid f a := by
  obtain ⟨t,⟨w,p,r⟩⟩ := a
  simp only [options,List.mem_map,List.mem_filter,bne_iff_ne,Entry.mk.injEq]
  constructor
  · rintro ⟨_,⟨ok,y⟩,rfl,rfl⟩
    obtain ⟨i,j,k,s⟩ := (rows_iff ..).mp ok
    exact ⟨rfl,i,j,k,s,y⟩
  rintro ⟨rfl,i,j,k,s,y⟩
  exact ⟨_,⟨(rows_iff ..).mpr ⟨i,j,k,s⟩,y⟩,rfl,rfl⟩

def choices (f : File) : List History → List (List Entry)
  | [] => [[]]
  | h::hs =>
    let tails := choices f hs
    (options f h).bind (fun a =>
      (tails.filter (fun l => l.all (follows f a))).map (fun l => a::l))

inductive Consistent (f : File) : List Entry → Prop where
  | nil : Consistent f []
  | cons {a xs} (localOK : Valid f a) (later : ∀ b ∈ xs, Agrees f a b)
      (rest : Consistent f xs) : Consistent f (a::xs)

theorem choices_iff (f hs xs) :
    xs ∈ choices f hs ↔ xs.map Entry.history=hs ∧ Consistent f xs := by
  induction hs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => ⟨rfl,.nil⟩,fun _ => .head _⟩
    | cons => simp [choices]
  | cons h hs ih =>
    rw [choices]
    simp only [Joint.collect,List.mem_map,List.mem_filter,List.all_eq_true,follows_iff,options_iff,ih]
    constructor
    · rintro ⟨a,⟨u,v⟩,us,⟨⟨s,w⟩,g⟩,rfl⟩
      exact ⟨by simp [u,s],.cons v g w⟩
    rintro ⟨eq,c⟩
    cases c with
    | nil => cases eq
    | @cons a us v g w =>
      obtain ⟨u,s⟩ := List.cons.inj eq
      exact ⟨a,⟨u,v⟩,us,⟨⟨s,w⟩,g⟩,rfl⟩

theorem memberValid (f xs) (h : Consistent f xs) (a) (p : a ∈ xs) :
    Valid f a := by
  induction h with
  | nil => cases p
  | cons v _ _ ih => rcases List.mem_cons.mp p with rfl|s; exact v; exact ih s

theorem compare (f xs) (h : Consistent f xs) (a b) (p : a ∈ xs) (q : b ∈ xs) :
    a=b ∨ Agrees f a b ∨ Agrees f b a := by
  induction h with
  | nil => cases p
  | cons _ g _ ih =>
    rcases List.mem_cons.mp p with rfl|l <;> rcases List.mem_cons.mp q with rfl|r
    · exact .inl rfl
    · exact .inr (.inl (g _ r))
    · exact .inr (.inr (g _ l))
    exact ih l r

end Dogma.Repeat.Common.Series
