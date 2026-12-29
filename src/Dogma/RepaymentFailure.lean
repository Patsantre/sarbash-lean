import Dogma.JournalPlanReasons
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Dogma.Repeat.Slice.Resolution.Next.Diagnosis
open Life Life.Ledger Revision Integrated Common Series Series.Dates



def Stop (q : Resolution.Request) (b : Batch) : Next.Problem → Prop
  | .earlier e => Public.PlanReview.Reason q e
  | .entries => ∃ u, Public.journalPlan q = .ok u ∧ ¬ Fresh q.atDays u.way b
  | .later e => ∃ u, Public.journalPlan q = .ok u ∧ Fresh q.atDays u.way b ∧
      Public.PlanReview.Reason (appended q b) e
  | .changedAllocation => ∃ u v, Public.journalPlan q = .ok u ∧ Fresh q.atDays u.way b ∧
      Public.journalPlan (appended q b) = .ok v ∧ u.allocation ≠ v.allocation
  | .noContinuation => ∃ u v, Public.journalPlan q = .ok u ∧ Fresh q.atDays u.way b ∧
      Public.journalPlan (appended q b) = .ok v ∧ u.allocation = v.allocation ∧
      ∀ a ∈ u.schedules, ∀ c ∈ v.schedules, ¬ Continuation q.atDays u.way b a c

theorem separated (i b u v) : connected i b u v = [] ↔
    ∀ a ∈ u.schedules, ∀ c ∈ v.schedules, ¬ Continuation i u.way b a c := by
  constructor
  · intro g a m c n h
    have e := (connected_iff i b u v a c).mpr ⟨m,n,h⟩
    rw [g] at e
    cases e
  · intro h
    cases k : connected i b u v with
    | nil => rfl
    | cons p ps =>
      obtain ⟨m,n,y⟩ := (connected_iff i b u v p.1 p.2).mp (by rw [k]; exact List.mem_cons_self ..)
      exact False.elim (h _ m _ n y)

theorem stopped (q b e) : Public.tryRepayment q b = .error e ↔ Stop q b e := by
  cases k : committed q with
  | error x =>
    cases e <;> simp [Stop,←Public.PlanReview.reason,Public.tryRepayment,attempt,Public.journalPlan,k]
  | ok u =>
    cases y : acceptable q.atDays u.way b with
    | false =>
      cases e <;> simp [Stop,←Public.PlanReview.reason,Public.tryRepayment,attempt,
        Public.journalPlan,k,←acceptable_iff,y]
    | true =>
      cases t : committed (appended q b) with
      | error x =>
        cases e <;> simp [Stop,←Public.PlanReview.reason,Public.tryRepayment,attempt,
          Public.journalPlan,k,←acceptable_iff,y,t]
      | ok v =>
        by_cases z : u.allocation = v.allocation
        · cases e <;> cases r : connected q.atDays b u v <;>
            simp [Stop,←Public.PlanReview.reason,Public.tryRepayment,attempt,
              Public.journalPlan,k,←acceptable_iff,y,t,join,z,←separated,r,List.isEmpty]
        · cases e <;> simp [Stop,←Public.PlanReview.reason,Public.tryRepayment,attempt,
            Public.journalPlan,k,←acceptable_iff,y,t,join,z]

theorem blocked (q b) : (∃ e, Stop q b e) ↔ ∀ p x a c, ¬CanContinue q b p x a c := by
  simp only [←stopped]
  have old := Public.PlanReview.continues q b
  have g : (∃ e, Public.tryRepayment q b = .error e) ↔ ¬ ∃ r, Public.tryRepayment q b = .ok r := by
    cases Public.tryRepayment q b <;> simp
  rw [g,old]
  simp

end Dogma.Repeat.Slice.Resolution.Next.Diagnosis
