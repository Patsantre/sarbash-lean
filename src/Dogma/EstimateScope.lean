import Dogma.EstimateTrials



set_option autoImplicit false
namespace Dogma.Injury.Estimate.Scope

inductive Reading where | lossOnly | limited
  deriving DecidableEq, Repr
inductive Decision where
  | valuation (value : Nat)
  | withinRequest (value : Nat)
  | review (value limit : Nat)
  | pending
  deriving DecidableEq, Repr

def value (o : Outcome) :=
  match o with
  | .exact n | .approximate n => some n
  | _ => none

def applyTo (r : Reading) (ask : Nat) (o : Outcome) :=
  match value o with
  | none => Decision.pending
  | some n =>
    match r with
    | .lossOnly => .valuation n
    | .limited => if n ≤ ask then .withinRequest n else .review n ask

structure Answer where
  loss : Outcome
  scope : Decision
  deriving DecidableEq, Repr

def consider (r : Reading) (id : Key) (s : Moment) (f c : Evidence) (ask provedAmount : Nat)
    (standard : Option Bool) (order : Option Order) : Answer :=
  let o := decideClaim id s f c provedAmount standard order
  ⟨o, applyTo r ask o⟩

theorem within (r a o n) :
    applyTo r a o=.withinRequest n ↔ r=.limited ∧ value o=some n ∧ n ≤ a := by
  cases r <;> cases e : value o <;> simp [applyTo,e]
  split <;> rename_i h <;> constructor <;> simp_all
  all_goals intro k; subst n; omega

theorem excess (r a o n m) :
    applyTo r a o=.review n m ↔ r=.limited ∧ value o=some n ∧ a=m ∧ a<n := by
  cases r <;> cases e : value o <;> simp [applyTo,e]
  split <;> rename_i h <;> constructor <;> simp_all
  all_goals intros; subst_vars; omega

theorem assessment (r i s f c a b o n) :
    consider r i s f c a b (some false) o=⟨.approximate n,.withinRequest n⟩ ↔
    f=.yes ∧ c=.yes ∧ (∃ y, o=some y ∧ y.known.through s=true ∧ y.episode=i ∧
      y.heardAll=true ∧ y.fair=true ∧ y.proportionate=true ∧ 0<n ∧ y.units=n) ∧
      r=.limited ∧ n ≤ a := by
  simp only [consider,Answer.mk.injEq,within]
  by_cases e : decideClaim i s f c b (some false) o=.approximate n
  · rw [e]
    obtain ⟨u,v,h⟩ := (causal ..).mp e
    simp [value,u,v,(judicial ..).mp h]
  · rw [causal,judicial] at e
    simp only [causal,judicial,e,false_and,false_iff]
    rintro ⟨u,v,h,_⟩
    exact e ⟨u,v,h⟩

namespace Trials
open Redress.Fault.Trials (day)
open Outage.Trials (order)
def check (n : Nat) (r := Reading.limited) :=
  consider r 3 (day 9) .yes .yes 40 0 (some false) (some (order n))

theorem border :
    check 21=⟨.approximate 21,.withinRequest 21⟩ ∧
    check 40=⟨.approximate 40,.withinRequest 40⟩ ∧
    check 41=⟨.approximate 41,.review 41 40⟩ ∧
    check 1000000=⟨.approximate 1000000,.review 1000000 40⟩ ∧
    check 1000000 .lossOnly=⟨.approximate 1000000,.valuation 1000000⟩ ∧
    check 0=⟨.rejectedOrder,.pending⟩ ∧
    consider .limited 3 (day 8) .yes .yes 40 41 (some false) (some (order 40))=⟨.assess,.pending⟩ ∧
    consider .limited 3 (day 9) .yes .yes 40 41 (some true) none=⟨.exact 41,.review 41 40⟩ ∧
    consider .limited 3 (day 9) .yes .no 40 41 (some false) (some (order 21))=⟨.causeMissing,.pending⟩ := by decide
end Trials
end Dogma.Injury.Estimate.Scope
