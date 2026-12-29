import Dogma.MortalSeries
set_option autoImplicit false
namespace Dogma.Mortal
open Cession (Side)

structure Information where
  deceased : Evidence
  personal : Evidence
  otherwise : Evidence
  deriving Repr, DecidableEq

def alternatives (i : Information) (b : Bond) (s : Side) (e : Death) (t : Moment) :=
  i.deceased.options.bind fun d =>
  i.personal.options.bind fun p =>
  i.otherwise.options.map fun a =>
    phase b ⟨⟨p,a⟩,⟨p,a⟩⟩ s e t d

theorem possible (i b s e t z) :
    z ∈ alternatives i b s e t ↔
    ∃ d p a, i.deceased.allows d=true ∧ i.personal.allows p=true ∧
      i.otherwise.allows a=true ∧ phase b ⟨⟨p,a⟩,⟨p,a⟩⟩ s e t d=z := by
  simp only [alternatives,Joint.collect,List.mem_map,Evidence.option_iff]
  exact ⟨fun ⟨d,h,p,u,a,v,r⟩ => ⟨d,p,a,h,u,v,r⟩,fun ⟨d,p,a,h,u,v,r⟩ => ⟨d,h,p,u,a,v,r⟩⟩

inductive Answer where | established (s : State) | missing | impossible
  deriving Repr, DecidableEq

def unique : List State → Answer
  | [] => .impossible
  | x::xs => if xs.all (· == x) then .established x else .missing

theorem definite (xs q) :
    unique xs=.established q ↔ q ∈ xs ∧ ∀ p ∈ xs,p=q := by
  cases xs with
  | nil => simp [unique]
  | cons x xs =>
    simp [unique,List.all_eq_true]
    by_cases h : x=q
    · subst x; simp
    · simp [h]; split <;> simp [h]

namespace Hall
open Tests
def order : Bond := {loan 10 with object:=.work 4}
def two : Item Delivery := ⟨1,17,day 6,⟨7,2,3,.work 4,2⟩⟩
def face (cut : Nat) := (balance order (day cut) [two]).openAmount
def number : State → Nat | .original => 0 | .ended => 1 | .estate => 2
def evidence : Nat → Evidence | 0 => .no | 1 => .yes | 2 => .unknown | _ => .conflict

def sheet (cut : Nat) : Answer → List Nat
  | .established s =>
    let z := figures (face cut) s
    [number s,z.1,z.2.1,z.2.2]
  | .missing => [3,0,0,0]
  | .impossible => []

def hearing (c d u v : Nat) :=
  let h := Information.mk (if d<14 then .unknown else .yes) (evidence u) (evidence v)
  let xs := alternatives h order .debtor ⟨75,2,day 12⟩ (day c)
  if d<c then [] else sheet c (unique xs)

def both (w : Nat) (u v : Bool) :=
  let p : Profile := ⟨⟨u,v⟩,⟨u,v⟩⟩
  let e : Death := ⟨75,if w=1 then 2 else if w=0 then 3 else 5,day 12⟩
  let a := phase order p .debtor e (day 12) true
  let b := phase order p .creditor e (day 12) true
  let q := figures (face 12) (if a=.original then b else a)
  [number a,number b,q.2.1,q.2.2,q.1]

theorem symmetry (w : Nat) (u v : Bool) :
    both w u v=
     if w=1 then (if u || v then [1,0,8,0,0] else [2,0,0,8,0])
     else if w=0 then (if u || v then [0,1,8,0,0] else [0,2,0,8,0])
     else [0,0,0,0,8] := by
  by_cases x : w=1 <;> by_cases y : w=0 <;> cases u <;> cases v <;>
    simp only [both,x,y,if_true,if_false] <;> rfl

theorem known :
    hearing 12 14 1 2=[1,0,8,0] ∧ hearing 12 14 2 1=[1,0,8,0] ∧
    hearing 12 14 2 0=[3,0,0,0] ∧ hearing 12 14 0 0=[2,0,0,8] ∧
    hearing 12 13 0 0=[3,0,0,0] ∧ hearing 11 13 2 2=[0,8,0,0] ∧
    hearing 12 11 1 0=[] ∧ hearing 12 14 3 1=[] ∧
    unique (alternatives ⟨.no,.yes,.yes⟩ order .debtor ⟨75,2,day 12⟩ (day 12))=
      .established .original := by repeat' first | apply And.intro | rfl
end Hall
end Dogma.Mortal
