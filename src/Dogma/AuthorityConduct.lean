import Dogma.AuthorityPresented
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Dogma.Verification.CitizenWait.Share.Ranges.Presented
open Company.Hold (Step)
open Redress.Delay (lateDebt debtor_iff)


structure Conduct where
  document : Key
  debt : Bond
  payee : Person
  unit : Nat
  observed : Moment
  withheld : Bool
  awaitingProof : Bool

def Current (f : File) (n : Nat) (t : Moment) (c : Conduct) :=
  c.document = f.g.document ∧ c.debt = f.p.bond ∧ c.payee = f.p.named ∧
  c.unit = n ∧ c.observed = t ∧ c.withheld = true ∧ c.awaitingProof = true

def facts (f : File) (n : Nat) (t : Moment) (c : Conduct) :=
  c.document == f.g.document && c.debt == f.p.bond && c.payee == f.p.named &&
  c.unit == n && c.observed == t && c.withheld && c.awaitingProof

theorem facts_iff (f n t c) : facts f n t c = true ↔ Current f n t c := by
  simp [facts,Current,and_assoc]



def held (p r b f x gs n s t) (cs : List Conduct) :=
  if cs.any (facts f n t) && lateDebt (posted f x t s).calendar n t then
    (read p r b f x gs n s t).map fun y => decide (y.delay = some false)
  else none

def Observed (p r f x n s t) (cs : List Conduct) :=
  ScopeOf p f x n s t ∧ Applicable r f x n s t ∧
    (∃ c ∈ cs, Current f n t c) ∧ Overdue (posted f x t s).calendar n t

theorem known (p r b f x gs n s t cs) :
    (held p r b f x gs n s t cs).isSome = true ↔ Observed p r f x n s t cs := by
  have a : (read p r b f x gs n s t).isSome = true ↔
      ScopeOf p f x n s t ∧ Applicable r f x n s t := by
    unfold read analyze
    by_cases i : ScopeOf p f x n s t <;> by_cases j : Applicable r f x n s t <;>
      simp [fits_iff,eligible_iff,i,j]
  have q : lateDebt (posted f x t s).calendar n t = true ↔
      Overdue (posted f x t s).calendar n t := debtor_iff ..
  unfold held Observed
  split
  next h =>
    simp only [Bool.and_eq_true,List.any_eq_true,facts_iff,q] at h
    have u := h.1
    have v := h.2
    simp [u,v,← a]
    cases read p r b f x gs n s t <;> simp
  next h =>
    simp only [Bool.and_eq_true,List.any_eq_true,facts_iff,q] at h
    simp [and_assoc,h]

theorem justified (p r b f x gs n s t cs) :
    held p r b f x gs n s t cs = some true ↔
      Observed p r f x n s t cs ∧ MayWait r f x n s t ∧ (b = true → Ready f gs t) := by
  by_cases h : Observed p r f x n s t cs
  · obtain ⟨scope,ap,seen,due⟩ := h
    have c : cs.any (facts f n t) = true := by simp [List.any_eq_true,facts_iff,seen]
    have d : lateDebt (posted f x t s).calendar n t = true := (debtor_iff ..).mpr due
    have e : analyze r b f x gs n s t = some (outcome r b f x gs n s t) :=
      if_pos ((eligible_iff ..).mpr ap)
    have u := (read_iff ..).mpr ⟨scope,(analyze_iff ..).mp e⟩
    have z := (protected_iff _ _ _ _ _ _ _ _ _ e due)
    simp only [held,c,d,Bool.and_self,if_true,u,Option.map,Option.some.injEq,decide_eq_true_eq,z,
      steps_iff _ _ _ _ _ _ _ _ _ _ e,true_or,and_true]
    simp [Observed,scope,ap,seen,due]
  · have e : held p r b f x gs n s t cs = none := by
      have q := mt (known p r b f x gs n s t cs).mp h
      cases k : held p r b f x gs n s t cs <;> simp_all
    simp [h,e]

end Dogma.Verification.CitizenWait.Share.Ranges.Presented
