import Dogma.Proper



set_option autoImplicit false
namespace Dogma.Proper
open Rank Quality

def stage (c : Pact) (floor : Nat) (prior : List (Item Delivery)) (e : Event)
    (later : List (Item Delivery)) :=
  quoted c && c.terms == Split.priority floor && decide (0 < floor ∧ floor ≤ c.senior.units) &&
    Trace.ordered (prior ++ e.act::later) && volume c.junior e.act.time prior == 0

def obeys (c : Pact) (floor : Nat) (due : Moment) (rules : List Standard.Rule)
    (v : Standard.Reading) (prior : List (Item Delivery)) (e : Event)
    (later : List (Item Delivery)) : Option Bool :=
  if stage c floor prior e later then
    some ((inspect v ⟨c.junior,due,rules⟩ e).finished &&
      (!bound c c.junior.debtor || decide (floor ≤ volume c.senior e.act.time prior)))
  else none

theorem stage_iff (c floor prior e later) : stage c floor prior e later = true ↔
    BankPair c ∧ c.terms = .priority floor ∧ 0 < floor ∧ floor ≤ c.senior.units ∧
    Trace.Admissible (prior ++ e.act::later) ∧ Received c.junior e.act.time prior 0 := by
  simp [stage,quoted_iff,Trace.ordered_iff,received_iff,and_assoc]

theorem obeys_iff (c floor due rules v prior e later) :
    obeys c floor due rules v prior e later = some true ↔
    stage c floor prior e later = true ∧ Exact v ⟨c.junior,due,rules⟩ e ∧ e.received = true ∧
    (c.debtorAssent = true → ∃ n, Received c.senior e.act.time prior n ∧ floor ≤ n) := by
  by_cases h : stage c floor prior e later = true
  · have pair := ((stage_iff ..).mp h).1
    have same : bound c c.junior.debtor = c.debtorAssent := by
      cases a : c.debtorAssent <;> simp [← Bool.not_eq_true,debtor_iff,pair,a]
    cases a : c.debtorAssent <;>
      simp [obeys,h,same,a,complete_iff,← received_iff,and_assoc]
  · simp [obeys,h]

theorem noReallocation (c : Pact) (x : Item Delivery) (ys : List (Item Delivery))
    (t : Moment) (h : c.debtorAssent = true) : distribute c x ys t = none := by
  simp [distribute,proceedings,h]

def examplePact (agreed known : Bool) :=
  {pact with junior:={pact.junior with units:=40},debtorAssent:=agreed,knows:=known}
def toSenior (n pos : Nat) (who := 20) : Item Delivery :=
  ⟨5,2,⟨5,pos⟩,⟨7,10,who,.money 1,n⟩⟩
def checkFirst (agree known : Bool) (before after : List (Item Delivery)) :=
  obeys (examplePact agree known) 30 ⟨5,1⟩ [⟨.term,7⟩] .alternative before ⟨received,7,true⟩ after

theorem sequence :
    (assess (examplePact true true) ⟨5,1⟩ [⟨.term,7⟩] .alternative ⟨received,7,true⟩ [] ⟨5,1⟩).1.finished = true ∧
    checkFirst false true [] [] = some true ∧ checkFirst false false [] [] = some true ∧
    checkFirst true true [] [] = some false ∧
    checkFirst true true [toSenior 29 0] [] = some false ∧
    checkFirst true true [toSenior 30 0] [] = some true ∧
    checkFirst true true [toSenior 30 0 31] [] = some false ∧
    checkFirst true true [] [toSenior 30 2] = some false ∧
    checkFirst true true [toSenior 30 1] [] = none := by decide
end Dogma.Proper
