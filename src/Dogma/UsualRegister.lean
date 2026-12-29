import Dogma.UsualBounds
import Dogma.SpecificAuthority
import Dogma.FactSource
set_option autoImplicit false
namespace Dogma.Usual
open Origin




structure Case where
  debt : Bond
  fact : Circumstance
  maker : Option Person
  powers : List Specific.Power
  byAction : Option Bool
  deriving Repr, DecidableEq

def direct (x : Case) : Option Bool :=
  match x.fact.kind with
  | .event => some false
  | .agreement | .conduct | .unilateral => some true
  | .damage | .unsupportedGain => x.byAction

def self (x : Case) : Option Bool := x.maker.map fun p => x.debt.debtor == p

def identity (x : Case) := (x.debt.deal,x.debt.key)

def authority (x : Case) :=
  match x.fact.kind,x.maker with
  | .unilateral,some a =>
      Specific.perform x.powers ⟨a,none,.create x.debt⟩ == some (Effect.established x.debt)
  | .unilateral,none => false
  | _,_ => x.maker.isNone && x.powers.isEmpty

def Bound (x : Case) : Prop :=
  if x.fact.kind=.unilateral then
    ∃ a, x.maker=some a ∧ x.debt.debtor≠x.debt.creditor ∧
      (x.debt.debtor=a ∨ ⟨.statute,⟨a,none,.create x.debt⟩⟩∈x.powers ∨
        ⟨.contract,⟨a,none,.create x.debt⟩⟩∈x.powers) ∧
      x.debt.basis=.unilateral ∧ 0<x.debt.units
  else x.maker=none ∧ x.powers=[]

theorem authority_iff (x : Case) : authority x=true ↔ Bound x := by
  cases a : x.fact.kind <;> cases b : x.maker <;>
    simp [authority,Bound,a,b,List.isEmpty,Specific.perform,action_iff,Permitted,
      Formation,Specific.action,Binds,Specific.power_iff,and_assoc]
  all_goals cases x.powers <;> simp [List.isEmpty]

def accepted (v : Reading) (x : Case) :=
  catalog v x.fact == some x.debt.basis && x.debt.debtor != x.debt.creditor &&
  decide (0<x.debt.units) && (x.byAction.isNone || x.byAction==direct x) && authority x

def Founded (v : Reading) (x : Case) :=
  Classifies v x.fact x.debt.basis ∧ x.debt.debtor≠x.debt.creditor ∧
  0<x.debt.units ∧ (x.byAction=none ∨ x.byAction=direct x) ∧ Bound x

theorem accepted_iff (v x) : accepted v x=true ↔ Founded v x := by
  cases h : x.byAction <;> simp [accepted,Founded,authority_iff,classifies_iff,and_assoc,h]

theorem held {v x} (h : Founded v x) : x.fact.occurred=true := h.1.1

theorem notAlone {v x} (h : Founded v x) (e : x.fact.kind=.unilateral)
    (n : self x=some false) :
    ∃ a, x.maker=some a ∧ a≠x.debt.debtor ∧
     (⟨.statute,⟨a,none,.create x.debt⟩⟩∈x.powers ∨
      ⟨.contract,⟨a,none,.create x.debt⟩⟩∈x.powers) := by
  have l := h.2.2.2.2
  rw [Bound,if_pos e] at l
  obtain ⟨a,m,_,p,_⟩ := l
  have q : x.debt.debtor≠a := by
    intro k
    simp [self,m,k] at n
  exact ⟨a,m,Ne.symm q,p.resolve_left q⟩

def distinct : List Case → Bool
  | [] => true
  | x::xs => xs.all (fun y => identity y != identity x) && distinct xs

inductive Register : List Case → Prop
  | empty : Register []
  | insert {x : Case} {xs : List Case} (fresh : ∀ y∈xs, identity y ≠ identity x)
      (rest : Register xs) : Register (x::xs)

theorem distinct_iff (xs) : distinct xs=true ↔ Register xs := by
  induction xs with
  | nil => exact ⟨fun _ => .empty,fun _ => rfl⟩
  | cons x xs ih =>
    simp only [distinct,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,ih]
    constructor
    · exact fun h => .insert h.1 h.2
    · intro h; cases h with | insert a b => exact ⟨a,b⟩

def valid (v : Reading) (xs : List Case) :=
  distinct xs && xs.all (accepted v)

def Admissible (v : Reading) (xs : List Case) :=
  Register xs ∧ ∀ x∈xs, Founded v x

theorem valid_iff (v xs) : valid v xs=true ↔ Admissible v xs := by
  simp [valid,Admissible,distinct_iff,List.all_eq_true,accepted_iff]

def single (xs : List Case) := xs.filter (fun x => x.fact.kind == .unilateral)

theorem single_iff (xs x) :
    x∈single xs ↔ x∈xs ∧ x.fact.kind=.unilateral := by simp [single,List.mem_filter]

theorem observed {v xs x} (h : Admissible v xs) (m : x∈single xs) :
    direct x=some true ∧ ∃ a, x.maker=some a ∧ self x=some (x.debt.debtor==a) := by
  obtain ⟨u,s⟩ := (single_iff ..).mp m
  have p := (h.2 x u).2.2.2.2
  rw [Bound,if_pos s] at p
  obtain ⟨a,r,_⟩ := p
  exact ⟨by simp [direct,s],a,r,by simp [self,r]⟩

end Dogma.Usual
