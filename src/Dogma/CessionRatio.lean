import Dogma.CessionPriority
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Cession.Warranty.Trials
open Cession.Trials

theorem premature :
    observed [finding (priorTo 9 5 0) 3 3] 3 3=[] ∧
    observed [finding (priorTo 9 5 0) 3 7] 5 7=[] ∧
    observed [finding (priorTo 9 5 0) 5 7] 5 7=[priorTo 9 5 0] ∧
    observed [finding (priorTo 2 5 0) 5 7] 5 7=[] ∧
    Priority.first [{m with id:=8,next:=2,date:=⟨5,0⟩},m]=[] := by
  repeat' first | apply And.intro | rfl

open Defence.Trials (early)
def objection13 := {finding (.objection 13) 1 2 with assignment:=early}
def allocation (a : List Key) (allowed : Bool) : Return.Risk :=
  ⟨early,.objection 13,a,allowed,true⟩

def fromDelivery (a : List Key) (allowed : Bool) :=
  Return.claim early (allocation a allowed) .list .equalUnit 80 100 (shipment 60 a allowed).1
    4 4 [objection13] []

theorem sameLoss (a : List Key) (allowed : Bool) :
    (shipment 60 a allowed).1=40 ∧
    (shipment 60 a allowed).2=Return.basis early (allocation a allowed) 4 4 [objection13] := ⟨rfl,rfl⟩

theorem objections (a : List Key) (allowed : Bool) :
    Return.basis early (allocation a allowed) 4 4 [objection13] =
    if allowed=true ∧ 13 ∈ a then [] else [.objection 13] := by
  change defects early [objection13] 4 4 a allowed=_
  have h : reaches early 4 4 objection13=true := rfl
  have w : objection13.why=.objection 13 := rfl
  by_cases c : allowed=true ∧ 13 ∈ a
  · have k := (onlyAccepted ..).mpr c
    rw [if_pos c]
    simp only [defects,List.filter_cons,h,w,k]
    rfl
  · have k : shift a allowed (.objection 13)=false := by
      rw [←Bool.not_eq_true,onlyAccepted];exact c
    simp [defects,h,w,k,c]

theorem sameProof (a : List Key) (allowed : Bool) (n d : Nat) :
    fromDelivery a allowed = .due n d ↔ (allowed=false ∨ 13 ∉ a) ∧ n=32 ∧ d=0 := by
  unfold fromDelivery
  refine (Return.due_iff ..).trans ?_
  simp only [(sameLoss a allowed).1,objections,List.filter_nil,List.map_nil]
  by_cases c : allowed=true ∧ 13 ∈ a
  · simp [c,c.1,c.2]
  · have e : allowed=false ∨ 13 ∉ a := by cases allowed <;> simp_all
    have nil : Many.Distinct ([] : List Key) := (Many.distinct_iff ..).mp rfl
    simp [c,e,allocation,Return.sum,Return.Value,Return.entitled,Return.applies,nil,early]
    omega
end Dogma.Cession.Warranty.Trials
