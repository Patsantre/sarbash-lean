import Dogma.FactSource
import Dogma.Knowledge
import Dogma.Defects



set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Origin.Purpose

def transaction : ActKind → Bool
  | .agreement | .unilateral => true
  | _ => false

def raw (r : Reading) (c : Circumstance) (intended : Bool) :=
  if transaction c.kind && !intended then none else catalog r c

theorem classifies (r : Reading) (c : Circumstance) (j : Bool) (g : Ground) : raw r c j=some g ↔
    Classifies r c g ∧ (c.kind=.agreement ∨ c.kind=.unilateral → j=true) := by
  rw [←classifies_iff]
  cases k : c.kind <;> cases j <;> simp [raw,transaction,k]

theorem immaterial (r : Reading) (c : Circumstance) (k : c.kind=.conduct) :
    raw r c true=raw r c false ∧
    (raw r c false=some .statute ↔ c.occurred=true ∧
      (c.reference=.code ∨ r=.explanation ∧ c.reference=.otherLaw)) := by
  constructor
  · simp [raw,transaction,k]
  rw [classifies]
  simp [Classifies,k]

theorem distinguishes (r : Reading) (c : Circumstance) : raw r c true≠raw r c false ↔
    c.occurred=true ∧ (c.kind=.agreement ∨ c.kind=.unilateral) := by
  cases k : c.kind <;> cases h : c.occurred <;> simp [raw,k,transaction,catalog,h]



structure Declaration where
  who : Person
  version : Nat
  before : Option Bond
  target : Change
  directed : Evidence
  deriving DecidableEq,Repr

def people (a : Action) : List Person :=
  match a.authority with
  | .bilateral m => m.people
  | .single p _ _ => [p]

def version (a : Action) :=
  match a.authority with
  | .bilateral m => m.draft
  | .single _ _ _ => 0

def concerns (a : Action) (q : Option Bond) (x : Change) (p : Person) (d : Declaration) :=
  d.who==p && d.version==version a && d.before==q && d.target==x

def agrees (a : Action) (q : Option Bond) (x : Change) (ds : List Declaration) (p : Person) :=
  match ds.filter (concerns a q x p) with
  | [d] => d.directed == Evidence.yes
  | _ => false

def lawfully (a q x ds) :=
  if (people a).all (agrees a q x ds) then applyAction a q x else none

def AllDirected (a : Action) (q : Option Bond) (x : Change) (ds : List Declaration) :=
  ∀ p∈people a, ∃ d, ds.filter (concerns a q x p)=[d] ∧ d.directed=.yes

theorem declared (a q x p d) : concerns a q x p d=true ↔
    d.who=p ∧ d.version=version a ∧ d.before=q ∧ d.target=x := by
  simp [concerns,and_assoc]

theorem exactly (a q x) (ds : List Declaration) (p : Person) :
    agrees a q x ds p=true ↔ ∃ d, ds.filter (concerns a q x p)=[d] ∧ d.directed=.yes := by
  cases h : ds.filter (concerns a q x p) with
  | nil => simp [agrees,h]
  | cons y ys => cases ys <;> simp [agrees,h]

theorem effect (a q x ds e) : lawfully a q x ds=some e ↔
    Permitted a q x e ∧ AllDirected a q x ds := by
  rw [lawfully,Defects.if_result,action_iff,and_comm]
  simp only [AllDirected,List.all_eq_true,exactly]

theorem actor (a q x ds e) (h : lawfully a q x ds=some e) (p) (m : p∈people a) :
    ∃ d∈ds,d.who=p ∧ d.version=version a ∧ d.before=q ∧ d.target=x ∧ d.directed=.yes := by
  obtain ⟨d,w,k⟩ := ((effect ..).mp h).2 p m
  have u : d∈ds.filter (concerns a q x p) := by rw [w];simp
  obtain ⟨i,j⟩ := List.mem_filter.mp u
  obtain ⟨f,g,y,z⟩ := (declared ..).mp j
  exact ⟨d,i,f,g,y,z,k⟩

theorem directedAlone (a q x ds e) (h : AllDirected a q x ds) :
    lawfully a q x ds=some e ↔ applyAction a q x=some e := by
  simp [effect,action_iff,h]
end Dogma.Origin.Purpose
