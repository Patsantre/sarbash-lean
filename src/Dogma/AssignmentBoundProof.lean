import Dogma.AssignmentBound
set_option autoImplicit false
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound
open Cession



structure Receipt where
  title : Bond
  wire : Item Delivery
  allocated : Evidence
  seen : Moment
  deriving Repr, DecidableEq

def usable (x : Docket) (d : Receipt) :=
  x.view==.realBefore && x.f.recordedBirth.isNone && d.title==x.f.price.initial.b &&
  x.f.price.wire==some d.wire && authentic x.f.price && d.allocated==.yes &&
  knownBy x.f.price==d.wire.time && d.wire.time.through d.seen &&
  d.seen.through x.known && d.wire.time.through x.instant

def Certified (x : Docket) (d : Receipt) :=
  x.view=.realBefore ∧ x.f.recordedBirth=none ∧ d.title=x.f.price.initial.b ∧
  x.f.price.wire=some d.wire ∧ Wire x.f.price ∧ d.allocated=.yes ∧
  knownBy x.f.price=d.wire.time ∧ d.wire.time.through d.seen=true ∧
  d.seen.through x.known=true ∧ d.wire.time.through x.instant=true

theorem usable_iff (x d) : usable x d=true ↔ Certified x d := by
  simp [usable,Certified,wire_iff,and_assoc]
  cases x.f.recordedBirth <;> simp [Option.isNone]

theorem lastDate (x d) (h : Certified x d) : d.wire.time.through x.instant=true :=
  h.2.2.2.2.2.2.2.2.2



def possibleBy (x : Docket) (d : Receipt) : Evidence :=
  if usable x d then
    match possible (atBirth x d.wire.time) with
    | .ok (.ok .yes) => .yes
    | _ => .unknown
  else .unknown

def universal (x : Docket) (d : Receipt) :=
  Certified x d ∧ ∀ a : Moment, a.through d.wire.time=true →
    ∃ n s z, Permitted (atBirth x a) n s z

theorem positive (x d) : possibleBy x d=.yes ↔ universal x d := by
  have cap : possibleBy x d=.yes ↔ Certified x d ∧
      possible (atBirth x d.wire.time)=.ok (.ok .yes) := by
    rw [←usable_iff]
    unfold possibleBy
    cases usable x d <;> simp
    cases possible (atBirth x d.wire.time) with
    | error => simp
    | ok k => cases k with
      | error => simp
      | ok e => cases e <;> simp
  rw [cap,possibility]
  constructor
  · rintro ⟨h,n,s,z,p⟩
    exact ⟨h,fun a r => ⟨n,s,z,transfer x a _ _ _ _ r (lastDate x d h) p⟩⟩
  · rintro ⟨h,k⟩
    exact ⟨h,k d.wire.time (by simp [Moment.through])⟩

def applyBy (x : Docket) (d : Receipt) (n : Item Statement) : Option (Share × Bal) :=
  if usable x d then
    match act (atBirth x d.wire.time) n with
    | .ok (.ok (.posted s z)) => some (s,z)
    | _ => none
  else none

theorem apply_iff (x d n s z) : applyBy x d n=some (s,z) ↔
    Certified x d ∧ ∀ a : Moment, a.through d.wire.time=true →
      Permitted (atBirth x a) n s z := by
  by_cases h : Certified x d
  · rw [←allDates x d.wire.time n s z (lastDate x d h)]
    simp only [applyBy,(usable_iff x d).mpr h,if_true,h,true_and]
    cases act (atBirth x d.wire.time) n with
    | error => simp
    | ok k => cases k with
      | error => simp
      | ok e => cases e <;> simp
  · simp [applyBy,usable_iff,h]

theorem possibleIfApplied (x d n s z) (p : applyBy x d n=some (s,z)) :
    possibleBy x d=.yes := by
  obtain ⟨h,r⟩ := (apply_iff ..).mp p
  exact (positive ..).mpr ⟨h,fun a k => ⟨n,s,z,r a k⟩⟩

end Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound
