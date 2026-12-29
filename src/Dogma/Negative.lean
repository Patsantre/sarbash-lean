import Dogma.EstimateTrials
import Dogma.Shop


set_option autoImplicit false
namespace Dogma.Injury.Restraint
open Redress
inductive Scope where | sale | purchase deriving DecidableEq, Repr
inductive Rule where | holder | maker deriving DecidableEq, Repr
structure Terms where
  id : Key
  deal : Deal
  user : Person
  owner : Person
  producer : Person
  classKey : Key
  scope : Scope
  start : Moment
  stop : Moment
  compatible : Evidence
  deriving DecidableEq, Repr
structure Lot where
  actor : Person
  holder : Person
  maker : Person
  group : Key
  bought : Bool
  distribution : Bool
  danger : Evidence
  purchaseDanger : Evidence
  start : Moment
  stop : Moment
  known : Moment
  established : Evidence
  deriving DecidableEq, Repr

def code (k : Nat) (a : Scope) := 2*k + (if a==.sale then 1 else 0)
theorem different (k l : Nat) (a b) : code k a=code l b ↔ k=l ∧ a=b := by
  cases a <;> cases b <;> simp [code] <;> omega

def duty (t : Terms) : Bond :=
  ⟨t.id,t.deal,t.id,.agreement,t.user,t.owner,.abstain,.other (code t.classKey t.scope),1⟩
def candidate (v : Rule) (t : Terms) (x : Lot) :=
  x.actor==t.user && x.group==t.classKey &&
    (match v with
     | .holder => x.holder != t.owner
     | .maker => x.maker != t.producer)
def actual (t : Terms) (x : Lot) :=
  if t.scope==.sale then x.distribution else x.bought
def clock (t : Terms) (x : Lot) (u s : Moment) :=
  u.through s && t.start.earlier t.stop && x.start.earlier x.stop &&
    t.user != t.owner && x.start.through x.known

def overlaps (t : Terms) (x : Lot) (u : Moment) :=
  t.start.through u && x.start.through u && t.start.earlier x.stop && x.start.earlier t.stop
def here (t : Terms) (x : Lot) (u : Moment) :=
  t.start.through u && x.start.through u && u.earlier t.stop && u.earlier x.stop

def verdict (v : Rule) (t : Terms) (x : Lot) (u s : Moment) : Evidence :=
  if !clock t x u s then .conflict
  else if candidate v t x && actual t x && overlaps t x u
  then if x.known.through s then x.established else .unknown
  else .no
def combine (a b : Evidence) : Evidence :=
  match a,b with
  | .conflict,_ | _,.conflict => .conflict
  | .no,_ | _,.no => .no
  | .yes,.yes => .yes
  | _,_ => .unknown
def dangerOf (t : Terms) (x : Lot) :=
  match t.scope with
  | .sale => x.danger
  | .purchase => x.purchaseDanger

def risk (t : Terms) (x : Lot) :=
  if actual t x then Evidence.yes else dangerOf t x
def injunction (v : Rule) (t : Terms) (x : Lot) (u s : Moment) : Evidence :=
  if !clock t x u s then .conflict
  else if candidate v t x && here t x u then
    let proof := if x.known.through s then x.established else Evidence.unknown
    combine t.compatible (combine proof (risk t x))
  else .no

theorem both (a b) : combine a b=.yes ↔ a=.yes ∧ b=.yes := by
  cases a <;> cases b <;> decide
theorem sold (v t x u s) : verdict v t x u s=.yes ↔
    clock t x u s=true ∧ candidate v t x=true ∧ actual t x=true ∧ overlaps t x u=true ∧ x.known.through s=true ∧
    x.established=.yes := by
  cases h0 : clock t x u s
  · simp [verdict,h0]
  cases a : candidate v t x <;> cases b : actual t x <;> cases h : overlaps t x u <;>
    cases k : x.known.through s <;> simp [verdict,h0,a,b,h,k]
theorem led (v t x u s) : injunction v t x u s=.yes ↔
    clock t x u s=true ∧ candidate v t x=true ∧ here t x u=true ∧ t.compatible=.yes ∧
    x.known.through s=true ∧ x.established=.yes ∧
    (actual t x=true ∨ dangerOf t x=.yes) := by
  have r : risk t x=.yes ↔ actual t x=true ∨ dangerOf t x=.yes := by
    cases a : actual t x <;> simp [risk,a]
  cases h0 : clock t x u s
  · simp [injunction,h0]
  cases a : candidate v t x <;> cases b : here t x u <;> cases k : x.known.through s <;>
    simp [injunction,h0,a,b,k,both,r,and_assoc]
theorem difference (t x) : candidate .maker t x=true ∧ candidate .holder t x=false ↔
    x.actor=t.user ∧ x.group=t.classKey ∧ x.maker≠t.producer ∧ x.holder=t.owner := by
  by_cases a : x.actor=t.user <;> by_cases b : x.group=t.classKey <;>
    simp [candidate,a,b,and_assoc]
theorem preventive (v t x u s) (notYet : actual t x=false) :
    (verdict v t x u s=.no ∧ injunction v t x u s=.yes) ↔
      clock t x u s=true ∧ candidate v t x=true ∧ here t x u=true ∧ t.compatible=.yes ∧ x.known.through s=true ∧
      x.established=.yes ∧ dangerOf t x=.yes := by
  rw [led]
  cases cl : clock t x u s <;> simp [verdict,notYet,cl]
theorem beyond (v t x u s) (valid : clock t x u s=true) (ends : x.stop.through u=true) : injunction v t x u s=.no := by
  have e : u.earlier x.stop=false := by
    rw [← Bool.not_eq_true,Moment.before_iff]
    rw [Moment.through_iff] at ends
    omega
  simp [injunction,valid,here,e]

def incident (t : Terms) (x : Lot) : Incident :=
  ⟨duty t,if x.start.earlier t.start then t.start else x.start,.forbidden⟩
def award (v t x u s) (z : Loss) (liable : Bool) :=
  if clock t x u s && verdict v t x u s==.yes then consequence (incident t x) u z liable
  else none
theorem damages (v t x u s z l b) : award v t x u s z l=some b ↔
    clock t x u s=true ∧ verdict v t x u s=.yes ∧ Redress.Interest (incident t x) u z ∧
    l=true ∧ z.id≠t.id ∧ newDuty (incident t x) z=b := by
  rw [award,Defects.if_result,cause]
  simp [incident,duty,and_assoc]

def prohibit (v t x u s) (d : Demand) :=
  clock t x u s && (duty t).matches d && injunction v t x u s==.yes
theorem requested (v t x u s d) : prohibit v t x u s d=true ↔
    clock t x u s=true ∧ d.byWhom=t.owner ∧ d.against=t.user ∧
    d.conduct=.abstain ∧ d.object=.other (code t.classKey t.scope) ∧ d.quantity=1 ∧ injunction v t x u s=.yes := by
  simp [prohibit,duty,Bond.matches,and_assoc]
  intro _
  exact and_congr eq_comm (and_congr eq_comm (and_congr eq_comm
    (and_congr eq_comm (and_congr eq_comm Iff.rfl))))
end Dogma.Injury.Restraint
