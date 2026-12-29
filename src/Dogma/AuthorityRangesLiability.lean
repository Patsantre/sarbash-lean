import Dogma.AuthorityRangesRun
import Dogma.FaultJudgment





set_option autoImplicit false
namespace Dogma.Verification.CitizenWait.Share.Ranges
open Redress

structure Record where
  unit : Nat
  caseFile : Fault.File

inductive Consequence where
  | noDelay
  | late (decision : Option Fault.Result)
  deriving Repr, DecidableEq



def decision (f : File) (n : Nat) (t : Moment) (d : Option Record) : Option Fault.Result := do
  let a ← d
  if a.unit == n && a.caseFile.breach.debt == f.p.bond &&
     a.caseFile.breach.event == t && a.caseFile.breach.kind == Redress.Breach.missing
  then some (Fault.resolve .business .text a.caseFile t) else none

theorem decision_iff (f n t d z) :
    decision f n t d = some z ↔
      ∃ a, d = some a ∧ a.unit = n ∧ a.caseFile.breach.debt = f.p.bond ∧
        a.caseFile.breach.event = t ∧ a.caseFile.breach.kind = .missing ∧
        Fault.resolve .business .text a.caseFile t = z := by
  cases d <;> simp [decision,and_assoc]

def assess (r b f x gs n sig t d) :=
  ((analyze r b f x gs n sig t).bind Finding.delay).map fun z =>
    if z then Consequence.late (decision f n t d) else .noDelay

theorem noDelay_iff (r b f x gs n sig t d) :
    assess r b f x gs n sig t d = some .noDelay ↔
      Applicable r f x n sig t ∧ ¬Delayed r b f x gs n sig t := by
  rw [←eligible_iff,←lag_iff]
  unfold assess analyze outcome
  cases eligible r f x n sig t <;>
    cases q : Scope.lag .whole b (focus r f n) x gs n sig t <;> simp [q]

theorem late_iff (r b f x gs n sig t d v) :
    assess r b f x gs n sig t d = some (.late v) ↔
      Applicable r f x n sig t ∧ Delayed r b f x gs n sig t ∧ decision f n t d = v := by
  rw [←eligible_iff,←lag_iff]
  unfold assess analyze outcome
  cases eligible r f x n sig t <;>
    cases q : Scope.lag .whole b (focus r f n) x gs n sig t <;> simp [q]



theorem diligent_iff (r b f x gs n sig t) (a : Fault.File)
    (debt : a.breach.debt = f.p.bond) (time : a.breach.event = t)
    (kind : a.breach.kind = .missing) (ok : Fault.Regular a t)
    (wrong : Fault.visible a.wrongful (Fault.record a.close t) = .yes)
    (validEvents : a.events.any (Fault.defective a.breach (Fault.record a.close t) .text) = false)
    (ordinary : Fault.standard .business a.facts a.breach.event = .fault)
    (grade : Fault.degree a (Fault.record a.close t) = none)
    (outside : a.events.any (Fault.force .text a.breach (Fault.record a.close t)) = false) :
    assess r b f x gs n sig t (some ⟨n,a⟩) = some (.late (some .diligent)) ↔
      Applicable r f x n sig t ∧ Delayed r b f x gs n sig t ∧
      Fault.visible a.review.diligence (Fault.record a.close t) = .yes ∧
      Fault.visible a.review.allMeasures (Fault.record a.close t) = .yes := by
  have c := Fault.diligence_iff .business .text a t ok (by simp [kind])
    wrong validEvents ordinary grade outside
  rw [Fault.literal] at c
  simp [late_iff,decision_iff,debt,time,kind,c]



theorem excusedStillLate (r b f x gs n sig t d v)
    (obs : assess r b f x gs n sig t d = some (.late (some v)))
    (given : v = .diligent ∨ v = .force) :
    Fault.liable v = .no ∧ Delayed r b f x gs n sig t ∧
      assess r b f x gs n sig t d ≠ some .noDelay := by
  refine ⟨?_,((late_iff ..).mp obs).2.1,by rw [obs]; simp⟩
  rcases given with rfl | rfl <;> rfl

end Dogma.Verification.CitizenWait.Share.Ranges
