import Dogma.SecondarySurplus
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Presentation.Prefix.Surplus
open Offset Register

def earlier (a : Docket) (d : Demand) (full : Evidence) (c : Choice) :=
  let b := residual a
  ready a d full && decide (a.history.request.what.amount ≤ (opening a).openAmount) &&
    (hear b d.time).isSome && decide (c∈choices b) && c.path.owns &&
    Trace.ordered (through b.entries d.time)

def read (v : View) (a : Docket) (d : Demand) (full : Evidence) (c : Choice) :=
  if earlier a d full c then
    run v (residual a) c.path {} (through (residual a).entries d.time)
  else none

def FileReady (a : Docket) (d : Demand) (full : Evidence) (c : Choice) :=
  let b := residual a
  Valid a d full ∧ a.history.request.what.amount ≤ (opening a).openAmount ∧
    (∃ n,HearingAt b d.time n) ∧ Known b c ∧ c.path.owns=true ∧
    Trace.Admissible (through b.entries d.time)

theorem ready_iff (a d full c) : earlier a d full c=true ↔ FileReady a d full c := by
  cases h : hear (residual a) d.time <;>
    simp [earlier,FileReady,complete,←hear_iff,h,choices_iff,Trace.ordered_iff,and_assoc]

theorem enteredAll (v a d full c s n) : read v a d full c=some (s,n) ↔
    FileReady a d full c ∧ Course v (residual a) c.path {}
      (through (residual a).entries d.time) s n := by
  cases h : earlier a d full c <;> simp [read,←ready_iff,h,account]

theorem noChange (v a d full c s) :
    read v a d full c=some (s,0) ↔ FileReady a d full c ∧
      Quota.account v.quota v.law (residual a) d.time c.path=some s := by
  rw [enteredAll,←account,unchanged,Quota.account_iff,Quota.play_iff]
  exact ⟨fun h => ⟨h.1,h.1.2.2.2.2.2,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem closed {v a d full c s n} (h : read v a d full c=some (s,n)) (k : 0<n) :
    let b := (residual a).facts.principal
    room s b=0 ∧ (opening a).credited+s.money b.b.key+s.offset b.b.key=a.relation.debt.units ∧
    Quota.account v.quota v.law (residual a) d.time c.path=none := by
  obtain ⟨m,r⟩ := (enteredAll ..).mp h
  have endPay := ((respect r (fun _ _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)).2.2.2 k)
  let b := (residual a).facts.principal
  have u : used s b.b.key=(opening a).openAmount := endPay
  obtain ⟨_,_,l,_⟩ := (opening_iff a (opening a)).mp rfl
  have w : room s b=0 := by
    unfold room
    rw [endPay]
    exact Nat.sub_self _
  refine ⟨w,?_,?_⟩
  · simp only [used] at u
    change (opening a).credited+s.money b.b.key+s.offset b.b.key=a.relation.debt.units
    omega
  cases j : Quota.account v.quota v.law (residual a) d.time c.path with
  | none => rfl
  | some z =>
    have q := Option.some.inj (h.symm.trans ((noChange ..).mpr ⟨m,j⟩))
    have y : n=0 := congrArg Prod.snd q
    omega

def amounts (v : View) (a : Docket) (d : Demand) (full : Evidence) (c : Choice) :=
  (read v a d full c).map fun q =>
    (opening a,(observed (residual a).facts q.1),q.2)

end Dogma.Secondary.Means.Instant.Presentation.Prefix.Surplus
