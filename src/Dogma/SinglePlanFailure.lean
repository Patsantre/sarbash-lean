import Dogma.RepaymentFailure
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 21000
namespace Dogma.Repeat.Slice.Resolution.Diagnosis
open Life Life.Ledger Revision Integrated Common Series Series.Dates

abbrev tapes (q : Resolution.Request) :=
  Public.slices q.atDays.source strict q.atDays.file q.order

def hasAllocation (q : Resolution.Request) :=
  ∃ d a x, tapes q = .ok (.ok (d,some a)) ∧ choose q.method a = some x

def Failure (q : Resolution.Request) : Resolution.Error → Prop
  | .outsideCosts => ¬ Calendar.Scoped q.sources q.atDays
  | .journal => Calendar.Scoped q.sources q.atDays ∧ ∃ e, tapes q = .error e
  | .series => Calendar.Scoped q.sources q.atDays ∧ ∃ e, tapes q = .ok (.error e)
  | .noTable => Calendar.Scoped q.sources q.atDays ∧ ∃ d, tapes q = .ok (.ok (d,none))
  | .noAllocation => Calendar.Scoped q.sources q.atDays ∧
      ∃ d a, tapes q = .ok (.ok (d,some a)) ∧ choose q.method a = none
  | .evenings e => Calendar.Scoped q.sources q.atDays ∧ hasAllocation q ∧
      Public.allEvenings q.atDays = .error e
  | .noCommon => Calendar.Scoped q.sources q.atDays ∧ hasAllocation q ∧
      ∃ vs, Public.allEvenings q.atDays = .ok vs ∧
      ∀ t ∈ vs, ¬ Calendar.CanUse q.atDays q.uniform t

theorem empty_iff {q : Resolution.Request} {vs}
    (h : Public.allEvenings q.atDays = .ok vs) :
    (vs.filter (Calendar.meets q.uniform)).isEmpty = true ↔
      ∀ t ∈ vs, ¬ Calendar.CanUse q.atDays q.uniform t := by
  obtain ⟨v,_,rfl⟩ := (Public.allEvenings_iff ..).mp h
  constructor
  · intro e t m y
    have u := (Calendar.all_iff ..).mp m
    have fit := (Calendar.meets_iff _ _ v u _).mpr y
    have a := List.mem_filter.mpr ⟨m,fit⟩
    cases k : List.filter (Calendar.meets q.uniform) (Calendar.all q.atDays (Calendar.dates q.atDays)) with
    | nil => rw [k] at a; cases a
    | cons _ _ => simp [k,List.isEmpty] at e
  · intro no
    cases k : List.filter (Calendar.meets q.uniform) (Calendar.all q.atDays (Calendar.dates q.atDays)) with
    | nil => rfl
    | cons t ts =>
      obtain ⟨m,fit⟩ := List.mem_filter.mp (k.symm ▸ List.mem_cons_self t ts :
        t ∈ (Calendar.all q.atDays (Calendar.dates q.atDays)).filter (Calendar.meets q.uniform))
      exact False.elim (no t m ((Calendar.meets_iff _ _ v ((Calendar.all_iff ..).mp m) _).mp fit))

theorem success (q u) : Public.singlePlan q = .ok u ↔
    Calendar.Scoped q.sources q.atDays ∧
    Public.slices q.atDays.source strict q.atDays.file q.order=.ok (.ok (u.result,some u.amounts)) ∧
    choose q.method u.amounts=some u.allocation ∧ Calendar.Valid q.atDays ∧
    Schedules q ≠ [] ∧ u.schedules = Schedules q := permitted_iff ..

theorem why (q e) : Public.singlePlan q = .error e ↔ Failure q e := by
  cases g : Calendar.allowedScope q.sources q.atDays with
  | false => cases e <;> simp [Public.singlePlan,permitted,Failure,←Calendar.scoped_iff,g]
  | true =>
    cases k : Public.slices q.atDays.source strict q.atDays.file q.order with
    | error r => cases e <;> simp [Public.singlePlan,permitted,Failure,←Calendar.scoped_iff,g,k,hasAllocation,tapes]
    | ok z =>
      cases z with
      | error r => cases e <;> simp [Public.singlePlan,permitted,Failure,←Calendar.scoped_iff,g,k,hasAllocation,tapes]
      | ok z =>
        obtain ⟨d,_|a⟩ := z
        · cases e <;> simp [Public.singlePlan,permitted,Failure,←Calendar.scoped_iff,g,k,hasAllocation,tapes]
        cases c : choose q.method a with
        | none => cases e <;> simp [Public.singlePlan,permitted,Failure,←Calendar.scoped_iff,g,k,hasAllocation,tapes,and_assoc,c]
        | some x =>
          cases p : Public.allEvenings q.atDays with
          | error r => cases e <;> simp [Public.singlePlan,permitted,Failure,←Calendar.scoped_iff,g,k,hasAllocation,tapes,and_assoc,c,complete,p]
          | ok vs =>
            have E := empty_iff (q:=q) p
            cases y : (vs.filter (Calendar.meets q.uniform)).isEmpty <;> cases e <;>
              simp [Public.singlePlan,permitted,Failure,←Calendar.scoped_iff,g,k,hasAllocation,tapes,and_assoc,c,complete,p,y,←E]

end Dogma.Repeat.Slice.Resolution.Diagnosis
