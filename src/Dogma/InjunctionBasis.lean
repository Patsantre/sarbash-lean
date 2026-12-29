import Dogma.NegativeBalance



set_option autoImplicit false
namespace Dogma.Injury.Restraint.Decision

structure Case where
  title : Bond
  first : Moment
  untilAt : Moment
  compatible : Evidence
  claimed : Demand
  filed : Moment
  heard : Moment
  deriving DecidableEq, Repr

structure Signal where
  key : Key
  belongs : Bond
  about : Demand
  first : Moment
  untilAt : Moment
  known : Moment
  proved : Evidence
  occurred : Bool
  risk : Evidence
  deriving DecidableEq, Repr

def valid (x : Case) (s : Signal) :=
  x.filed.through x.heard && x.first.earlier x.untilAt &&
  s.first.earlier s.untilAt && x.title.debtor != x.title.creditor &&
  s.first.through s.known

def concerns (x : Case) (s : Signal) :=
  x.title.conduct == .abstain && s.belongs == x.title && x.title.matches s.about

def present (x : Case) (s : Signal) (u : Moment) :=
  x.first.through u && s.first.through u &&
  u.earlier x.untilAt && u.earlier s.untilAt

def fact (x : Case) (s : Signal) : Evidence :=
  if s.known.through x.heard then combine s.proved (if s.occurred then .yes else s.risk)
  else .unknown

def basis (x : Case) (s : Signal) : Evidence :=
  if !valid x s then .conflict
  else if concerns x s && present x s x.filed then combine x.compatible (fact x s)
  else .no

def wants (x : Case) (s : Signal) : Evidence :=
  if x.title.matches x.claimed then basis x s else .no

theorem onFacts (x s) : fact x s=.yes ↔ s.known.through x.heard=true ∧
    s.proved=.yes ∧ (s.occurred=true ∨ s.risk=.yes) := by
  cases k : s.known.through x.heard <;> cases a : s.occurred <;> simp [fact,k,a,both]

theorem ground (x s) : basis x s=.yes ↔
    valid x s=true ∧ x.title.conduct=.abstain ∧ s.belongs=x.title ∧
    x.title.answer=s.about ∧ present x s x.filed=true ∧ x.compatible=.yes ∧
    s.known.through x.heard=true ∧ s.proved=.yes ∧ (s.occurred=true ∨ s.risk=.yes) := by
  have h : basis x s=.yes ↔ valid x s=true ∧ concerns x s=true ∧
      present x s x.filed=true ∧ x.compatible=.yes ∧ fact x s=.yes := by
    cases a : valid x s <;> cases b : concerns x s <;>
      cases c : present x s x.filed <;> simp [basis,a,b,c,both]
  simp only [h,concerns,Bool.and_eq_true,beq_iff_eq,exact_request,onFacts,and_assoc]

theorem request (x s) : wants x s=.yes ↔ x.title.answer=x.claimed ∧ basis x s=.yes := by
  rw [← exact_request]
  cases h : x.title.matches x.claimed <;> simp [wants,h]

theorem beforeAct (x s) (n : s.occurred=false) : wants x s=.yes ↔
    x.title.answer=x.claimed ∧ valid x s=true ∧ x.title.conduct=.abstain ∧
    s.belongs=x.title ∧ x.title.answer=s.about ∧ present x s x.filed=true ∧
    x.compatible=.yes ∧ s.known.through x.heard=true ∧ s.proved=.yes ∧ s.risk=.yes := by
  simp [request,ground,n]

theorem sameObject (x s) (h : wants x s=.yes) :
    s.about=x.claimed ∧ x.claimed.conduct=.abstain ∧
    x.claimed.byWhom=x.title.creditor ∧ x.claimed.against=x.title.debtor ∧
    x.claimed.object=x.title.object ∧ x.claimed.quantity=x.title.units := by
  obtain ⟨r,b⟩ := (request ..).mp h
  obtain ⟨_,a,_,o,_⟩ := (ground ..).mp b
  rw [← o,← r]
  simp [Bond.answer,a]
end Dogma.Injury.Restraint.Decision
