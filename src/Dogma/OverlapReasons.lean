import Dogma.OverlapConsistent
set_option autoImplicit false
namespace Dogma.Overdue.Overlap
open Injury.Selection (Event Lock)



inductive Why where
  | noneFiled
  | elsewhere (origin : Injury.Selection.Basis)
  | inactive (origin : Injury.Selection.Basis)
  | byLaw (n : Key)
  | byContract (n : Key)
  | different (n : Key) (origin : Injury.Selection.Basis)
  | ineffective (n : Key) (origin : Injury.Selection.Basis)
  | special (n : Key) (origin : Injury.Selection.Basis) (effect : Exception)
  deriving Repr, DecidableEq

def Why.initial : Why → Rule
  | .noneFiled | .elsewhere _ | .inactive _ => .interest
  | .byLaw _ => .openIssue
  | .special _ _ e => explicit e
  | _ => .penalty

def exceptionFor (t : Event) (n : Key) : Option Clause → List Why
  | none => [.byContract n]
  | some x =>
    if x.event=t then
      x.applicable.options.map (fun b =>
        if b then .special n x.kind x.effect else .ineffective n x.kind)
    else [.different n x.kind]

def ifActive (t : Event) (x : Option Clause) : Injury.Selection.Basis → List Why
  | .law k => [.byLaw k]
  | .clause k => exceptionFor t k x

def reasons (t : Event) (x : Option Clause) : Option Fine → List Why
  | none => [.noneFiled]
  | some a =>
    if a.event=t then
      a.effective.options.bind fun b => if b then ifActive t x a.source else [.inactive a.source]
    else [.elsewhere a.source]

theorem alternativesFor (t n x) :
    (exceptionFor t n x).map Why.initial = change t .book x := by
  cases x with
  | none => rfl
  | some a =>
    by_cases h : a.event=t
    · cases e : a.applicable <;>
        simp [exceptionFor,h,e,change,Evidence.options,Evidence.allows,Why.initial,ordinary]
    · simp [exceptionFor,h,change,Why.initial,ordinary]

theorem activeRules (t x a) : (ifActive t x a.source).map Why.initial=applyRule t .book x a := by
  cases h : a.source <;> simp [ifActive,applyRule,h,Why.initial,alternativesFor]

theorem reasonList (t x f) :
    (reasons t x f).map Why.initial=choices t .book x f := by
  cases f with
  | none => rfl
  | some a =>
    by_cases h : a.event=t
    · cases e : a.effective <;>
        simp [reasons,h,e,choices,Evidence.options,Evidence.allows,Why.initial,
          List.bind,activeRules]
    · simp [reasons,h,choices,Why.initial]

def grounds (t : Event) (v : Lock) (c s : Moment) (xs : List (Item Plea)) x f (r : Rule) :=
  (reasons t x f).filter fun z => decide (r ∈ select t v c s xs z.initial)

def explain (t v c s xs x f) :=
  (remedies t v c s xs x f).map fun rs =>
    rs.map (fun r => (r,grounds t v c s xs x f r))

theorem projection (t v c s xs x f) :
    (explain t v c s xs x f).map (List.map Prod.fst)=remedies t v c s xs x f := by
  cases h : remedies t v c s xs x f <;> simp [explain,h,Function.comp_def]

theorem exactEntry (t v c s xs x f out r ws)
    (h : explain t v c s xs x f=some out) :
    (r,ws) ∈ out ↔
    ws=grounds t v c s xs x f r ∧ ws≠[] := by
  simp [explain] at h
  obtain ⟨rs,u,rfl⟩ := h
  have appear : r ∈ rs ↔ grounds t v c s xs x f r≠[] := by
    rw [explains _ _ _ _ _ _ _ _ _ u,←reasonList]
    constructor
    · rintro ⟨k,hk,m⟩
      obtain ⟨z,z1,rfl⟩ := List.mem_map.mp hk
      have member : z ∈ grounds t v c s xs x f r :=
        List.mem_filter.mpr ⟨z1,decide_eq_true m⟩
      intro no; rw [no] at member; cases member
    · intro ne
      have one : ∃ z, z ∈ grounds t v c s xs x f r := by
        cases q : grounds t v c s xs x f r with
        | nil => exact (ne q).elim
        | cons z zs => exact ⟨z,List.mem_cons_self _ _⟩
      obtain ⟨z,m⟩ := one
      obtain ⟨a,b⟩ := List.mem_filter.mp m
      exact ⟨_,List.mem_map.mpr ⟨z,a,rfl⟩,of_decide_eq_true b⟩
  constructor
  · intro u
    obtain ⟨y,p,e⟩ := List.mem_map.mp u
    cases e
    exact ⟨rfl,appear.mp p⟩
  · rintro ⟨rfl,k⟩
    exact List.mem_map.mpr ⟨r,appear.mpr k,rfl⟩

theorem includesWhy (t v c s xs x f r z) :
    z ∈ grounds t v c s xs x f r ↔ z ∈ reasons t x f ∧ r ∈ select t v c s xs z.initial := by
  simp [grounds,List.mem_filter]

namespace Trials
def traced (e : Exception) (p q : Evidence) :=
  explain t .request cut cut [filed] (some {condition e with applicable:=p})
    (some {fine with effective:=q})

theorem sameOutcome :
    traced .keepInterest .yes .unknown=some [(.interest,[
      .inactive (.clause 31),.special 31 (.clause 32) .keepInterest])] ∧
    traced .choose .unknown .yes=some [(.penalty,[
      .ineffective 31 (.clause 32),.special 31 (.clause 32) .choose])] ∧
    traced .choose .conflict .unknown=none ∧
    explain t .request cut cut [filed] none none=some [(.interest,[.noneFiled])] ∧
    explain t .request cut cut [filed] none (some {fine with source:=.law 1})=
      some [(.openIssue,[.byLaw 1])] ∧
    explain t .request cut cut [filed] none (some fine)=some [(.penalty,[.byContract 31])] := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Overdue.Overlap
