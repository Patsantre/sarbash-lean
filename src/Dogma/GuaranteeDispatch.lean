import Dogma.GuaranteeCession



set_option autoImplicit false
namespace Dogma.Guarantee.Sent
open Obligations.IndependentGuarantee Commencement
def fits (s : Stamp) (n : Nat) := s.ordinal=none ∨ s.ordinal=some n
def le (s t : Stamp) (i j : Nat) := s.day<t.day ∨ (s.day=t.day ∧ i≤j)
def must (s t : Stamp) : Bool :=
  decide (s.day<t.day) || (s.day==t.day && match s.ordinal,t.ordinal with
    | some i,some j => decide (i≤j)
    | some i,none => i==0
    | _,_ => false)
def may (s t : Stamp) : Bool :=
  decide (s.day<t.day) || (s.day==t.day && match s.ordinal,t.ordinal with
    | some i,some j => decide (i≤j)
    | _,_ => true)
def Answer (s t : Stamp) := ∀ i j, fits s i → fits t j → le s t i j
def Possible (s t : Stamp) := ∃ i j, fits s i ∧ fits t j ∧ le s t i j
theorem required (s t : Stamp) : must s t=true ↔ Answer s t := by
  cases x : s.ordinal <;> cases y : t.ordinal <;> simp [must,x,y,Answer,fits,le]
  · exact ⟨fun h _ _ => .inl h,fun h => by have u := h 1 0; omega⟩
  · rename_i n
    exact ⟨fun h _ => .inl h,fun h => by have u := h (n+1); omega⟩
  · rename_i n
    constructor
    · intros
      omega
    · intro h
      have u := h n 0 rfl
      omega

theorem possible (s t : Stamp) : may s t=true ↔ Possible s t := by
  cases x : s.ordinal <;> cases y : t.ordinal <;> simp [may,x,y,Possible,fits,le]
  all_goals
    constructor
    · intro h
      first | refine ⟨0,0,?_⟩ | refine ⟨s.ordinal.getD 0,?_⟩
      all_goals simp [x]
      all_goals omega
    · intro h
      first | obtain ⟨i,j,h⟩ := h | obtain ⟨i,h⟩ := h
      all_goals omega

def send (a : Action Key) (toWhom : Person) : Entry Key Person := ⟨5,3,toWhom,⟨2,1⟩,a,true⟩
def got : Entry Key Person := ⟨5,3,1,⟨4,1⟩,.received,true⟩
def openAt (es : List (Entry Key Person)) (v : Start Key) (q : When) :=
  let c : Case Key Person := {sentOn:=none,issueHistory:=some {entries:=es,completeThrough:=some (.endOfDay 7)}}
  let g := Match.doc .prohibited
  c.opening {g with validity:={g.validity with start:=v}} q
def gate (es : List (Entry Key Person)) (v : Start Key) (day : Nat) :=
  (openAt es v (.endOfDay day)).toOption.map Option.isSome
theorem transit :
    gate [send .prepared 1] .dispatch 3=some false ∧
    gate [send .dispatched 1,got] .dispatch 3=some true ∧
    gate [send .dispatched 1,got] .receipt 3=some false ∧
    gate [send .dispatched 1,got] .receipt 4=some true ∧
    gate [send .handedOver 2] .dispatch 3=some true ∧
    gate [send .handedOver 2] .receipt 3=some false ∧
    gate [send .handedOver 1] .receipt 3=some true ∧
    gate [send .dispatched 7] .dispatch 3=some false ∧
    gate [{send .dispatched 1 with sender:=2}] .dispatch 3=some false ∧
    gate [{send .dispatched 1 with document:=9}] .dispatch 3=some false ∧
    gate [send .dispatched 1] (.dated 5) 3=some false := by
  repeat' first | apply And.intro | rfl

def entry (day n : Nat) : Stamp := ⟨day,if n=9 then none else some n⟩
def prior (day a b : Nat) :=
  let s := entry 14 a
  let t := entry day b
  let old := match s.reached (.forEvent day t.ordinal) with
    | .ok v => v.toNat
    | .error _ => 2
  [if must s t then 1 else if may s t then 2 else 0,old,400*(must s t).toNat,400*(may s t).toNat]
theorem two_clocks : prior 14 9 9 = [2,1,0,400] ∧ prior 14 0 9=[1,1,400,400] ∧
    prior 14 2 1=[0,0,0,0] ∧ prior 14 2 2=[1,1,400,400] := by
  repeat' first | apply And.intro | rfl


def archive (day a b : Nat) :=
  let s := entry 14 a
  let t := entry day b
  let k := if must s t then 1 else if may s t then 2 else 0
  [k,k,400*(must s t).toNat,400*(may s t).toNat]
theorem agreed_limits (day a b : Nat) :
    (prior day a b).drop 2=(archive day a b).drop 2 ∧
    archive 14 9 9=[2,2,0,400] ∧ archive 14 9 9≠prior 14 9 9 := by
  exact ⟨rfl,rfl,by decide⟩
end Dogma.Guarantee.Sent
