import Dogma.PledgeSurvives
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current
open Denial Promise




def Timely (i : Input) (p : Party) (t : Moment) :=
  i.data.signed.through i.facts.starts=true ∧
  i.facts.starts.day=i.file.payment.i.effectiveFrom ∧
  i.facts.starts.through p.event=true ∧ i.data.born.earlier p.event=true ∧
  p.event.through p.since=true ∧ p.since.through t=true ∧
  t.through i.file.payment.move.date=true ∧ t.through i.file.cut=true ∧
  (∀ d, i.facts.starts.day≤d → d≤t.day → i.file.payment.i.activeOn d=true) ∧
  (∀ o, i.offer=some o → p.since.through o.request.offered.time=true ∧
      o.request.offered.time.through t=true)

def Ready (i : Input) (p : Party) (t : Moment) :=
  collision i=false ∧ Attached i ∧ Different i p ∧ Timely i p t

def dating (i : Input) (p : Party) (t : Moment) :=
  let start := i.facts.starts
  i.data.signed.through start && start.day==i.file.payment.i.effectiveFrom &&
  start.through p.event && i.data.born.earlier p.event &&
  p.event.through p.since && p.since.through t && t.through i.file.payment.move.date &&
  t.through i.file.cut &&
  (if t.day<start.day then true else inclusive i.file.payment.i.activeOn start.day (t.day-start.day)) &&
  (match i.offer with
   | none => true
   | some o => p.since.through o.request.offered.time && o.request.offered.time.through t)

theorem dating_iff (i p t) : dating i p t=true ↔ Timely i p t := by
  have days : (if t.day<i.facts.starts.day then true else
      inclusive i.file.payment.i.activeOn i.facts.starts.day (t.day-i.facts.starts.day))=true ↔
      ∀ d, i.facts.starts.day≤d → d≤t.day → i.file.payment.i.activeOn d=true := by
    split
    · exact ⟨fun _ _ _ _ => by omega,fun _ => rfl⟩
    rw [inclusive_iff,Nat.add_sub_of_le (by omega : i.facts.starts.day≤t.day)]
  cases h : i.offer <;> simp [dating,Timely,h,and_assoc] <;> intros <;> simpa using days

def allowed (i : Input) (p : Party) (t : Moment) :=
  !collision i && (Denial.linked i).toOption.isSome &&
  p.now != i.file.payment.i.surety && i.file.payment.i.creditor != p.now && dating i p t

theorem allowed_iff (i p t) : allowed i p t=true ↔ Ready i p t := by
  have a : (Denial.linked i).toOption.isSome=true ↔ Attached i := by
    rw [←Denial.linked_iff]
    cases Denial.linked i <;> simp [Except.toOption]
  simp [allowed,Ready,Different,a,dating_iff,and_assoc]
end Dogma.Personal.Transfer.Collateral.Damage.Current
