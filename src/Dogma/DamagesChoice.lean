import Dogma.ReplaceTrials
import Obligations.PenaltyRecovery


set_option autoImplicit false
namespace Dogma.Injury.Selection
open Obligations.Penalty (DamagesRule)
open Obligations.Damages.PenaltyRecovery (Kind Remedy)

inductive Basis where | law (id : Key) | clause (id : Key) deriving Repr, DecidableEq
structure Source where
  basis : Basis
  deal : Deal
  affected : Key
  applies : Evidence
  form : Kind
  deriving DecidableEq
def types (b : Bond) (cond : Option Source) :=
  match cond with
  | none => [Kind.offset]
  | some z =>
    if z.deal==b.deal && z.affected==b.key then
      z.applies.options.map fun (confirmed : Bool) => if confirmed then z.form else Kind.offset
    else [Kind.offset]
theorem effective (b x k) (h : k≠Kind.offset) :
    k ∈ types b (some x) ↔ x.deal=b.deal ∧ x.affected=b.key ∧
      x.applies.allows true=true ∧ x.form=k := by
  by_cases a : x.deal=b.deal <;> by_cases t : x.affected=b.key <;>
    simp [types,a,t,List.mem_map,Evidence.option_iff,h]
  constructor
  · rintro ⟨v,ok,e⟩
    cases v <;> simp at e
    · exact False.elim (h e.symm)
    exact ⟨ok,e⟩
  exact fun ⟨ok,e⟩ => ⟨true,ok,e⟩

inductive Phase where | intention | filed | collected | transfer deriving DecidableEq, Repr
inductive Lock where | request | recovery deriving DecidableEq, Repr
structure Action where
  party : Person
  against : Person
  key : Key
  episode : Key
  phase : Phase
  remedy : Remedy
  known : Moment
  proof : Evidence
  deriving DecidableEq
structure Event where
  obligation : Bond
  id : Key
  stamp : Moment
  kind : Redress.Breach
  deriving Repr, DecidableEq

def Event.suitable (t : Event) :=
  match t.obligation.conduct with
  | .doAct => t.kind==Redress.Breach.missing || t.kind==Redress.Breach.defective
  | .abstain => t.kind==Redress.Breach.forbidden

theorem suitable_iff (t : Event) : t.suitable=true ↔
    (t.obligation.conduct=.doAct ∧ (t.kind=.missing ∨ t.kind=.defective)) ∨
    (t.obligation.conduct=.abstain ∧ t.kind=.forbidden) := by
  cases h : t.obligation.conduct <;> simp [Event.suitable,h]

def qualifies (v : Lock) (t : Event) (cut : Moment) (x : Item Action) :=
  x.deal==t.obligation.deal && x.what.key==t.obligation.key && x.what.episode==t.id &&
    x.what.party==t.obligation.creditor && x.what.against==t.obligation.debtor &&
    t.stamp.through x.time && x.time.through cut &&
      (x.what.phase==.collected || (x.what.phase==.filed && v==.request))

def evidence (s : Moment) (x : Item Action) :=
  if !x.time.through x.what.known then Evidence.conflict
  else if x.what.known.through s then x.what.proof else .unknown
def first (s : Moment) : List (Item Action) → List (Option Remedy)
  | [] => [none]
  | a::xs => (evidence s a).options.bind fun b =>
    (first s xs).map fun tail => if b then some a.what.remedy else tail

inductive BasisFor (s : Moment) : List (Item Action) → Option Remedy → Prop
  | free : BasisFor s [] none
  | skip {a xs r} : (evidence s a).allows false=true → BasisFor s xs r →
      BasisFor s (a::xs) r
  | take {a xs r} : (evidence s a).allows true=true → BasisFor s xs r →
      BasisFor s (a::xs) (some a.what.remedy)

theorem first_iff (s es r) : r ∈ first s es ↔ BasisFor s es r := by
  induction es generalizing r with
  | nil =>
    simp [first]
    exact ⟨fun h => h.symm ▸ BasisFor.free,fun h => by cases h; rfl⟩
  | cons a xs ih =>
    simp only [first,Joint.collect,List.mem_map,Evidence.option_iff,ih]
    constructor
    · rintro ⟨b,h,r,k,rfl⟩
      cases b
      · exact .skip h k
      exact .take h k
    intro h
    cases h with
    | skip e tail => exact ⟨false,e,_,tail,rfl⟩
    | take e tail => exact ⟨true,e,_,tail,rfl⟩

theorem irrevocable (a xs s) (h : evidence s a=.yes) (r)
    (p : r ∈ first s (a::xs)) : r=some a.what.remedy := by
  cases (first_iff ..).mp p with
  | take => rfl
  | skip e => simp [h,Evidence.allows] at e

def alternatives : Option Remedy → List DamagesRule
  | none => [.choosePenalty,.chooseLoss]
  | some .penalty => [.choosePenalty]
  | some .damages => [.chooseLoss]
def pick (v : Lock) (t : Event) (u s : Moment) (es : List (Item Action)) (k : Kind) : List DamagesRule :=
  match k with
  | .offset => [.offset]
  | .exclusive => [.exclusive]
  | .cumulative => [.cumulative]
  | .alternative => (first s (es.filter (qualifies v t u))).bind alternatives
def allowed (v : Lock) (t : Event) (u s : Moment) (es : List (Item Action)) (x : Option Source) :=
  if Trace.ordered es && t.stamp.through u && u.through s then
    (types t.obligation x).bind (pick v t u s es)
  else []
theorem right (v t u s es x k) :
    k ∈ allowed v t u s es x ↔ Trace.Admissible es ∧ t.stamp.through u=true ∧
      u.through s=true ∧ ∃ f ∈ types t.obligation x, k ∈ pick v t u s es f := by
  simp [allowed,Price.on,Joint.collect,Trace.ordered_iff,and_assoc]
theorem choices (v t u s es k) : k ∈ pick v t u s es .alternative ↔
    ∃ r, BasisFor s (es.filter (qualifies v t u)) r ∧ k ∈ alternatives r := by
  simp [pick,Joint.collect,first_iff]

theorem fixed (v t u s) (es : List (Item Action)) (a xs) (h : es.filter (qualifies v t u)=a::xs)
    (c : evidence s a=.yes) (k) (p : k ∈ pick v t u s es .alternative) :
    (a.what.remedy=.penalty ∧ k=.choosePenalty) ∨ (a.what.remedy=.damages ∧ k=.chooseLoss) := by
  obtain ⟨r,z,f⟩ := (choices ..).mp p
  rw [h] at z
  rw [irrevocable _ _ _ c _ ((first_iff ..).mpr z)] at f
  cases q : a.what.remedy <;> simp [q,alternatives] at f ⊢ <;> exact f
end Dogma.Injury.Selection
