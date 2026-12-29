import Dogma.FaultTrials
set_option autoImplicit false
namespace Dogma.Redress.Fault



def bearer (u : View) (a : File) (t : Moment) :=
  if a.breach.event.through t && a.breach.kind != .none &&
      a.breach.debt.debtor != a.breach.debt.creditor && a.wrongful.fact==.yes &&
      standard u a.facts a.breach.event == .fault then some a.breach.debt.debtor else none

def observedBearer (u : View) (a : File) (t : Moment) :=
  if a.breach.event.through a.wrongful.atTime && a.wrongful.atTime.through (record a.close t)
    then (bearer u a t).map (fun p => (p,a.breach.event))
    else none

theorem bearer_iff (u a t x) :
    bearer u a t=some x ↔ a.breach.event.through t=true ∧ a.breach.kind≠.none ∧
      a.breach.debt.debtor≠a.breach.debt.creditor ∧ a.wrongful.fact=.yes ∧
      standard u a.facts a.breach.event=.fault ∧ a.breach.debt.debtor=x := by
  simp [bearer,and_assoc]

theorem observed_iff (u a t x s) :
    observedBearer u a t=some (x,s) ↔
      bearer u a t=some x ∧ a.breach.event=s ∧ a.breach.event.through a.wrongful.atTime=true ∧
      a.wrongful.atTime.through (record a.close t)=true := by
  cases g : bearer u a t <;> simp [observedBearer,g,and_assoc,and_left_comm,and_comm]

theorem adverse (u v a t x)
    (h : Regular a t) (p : a.breach.kind≠.none)
    (diff : a.breach.debt.debtor≠a.breach.debt.creditor)
    (stamp : a.breach.event.through a.wrongful.atTime=true)
    (w : visible a.wrongful (record a.close t)=.yes)
    (ok : a.events.any (defective a.breach (record a.close t) v)=false)
    (std : standard u a.facts a.breach.event=.fault) :
    bearsBurden u v a t=some x ↔
      observedBearer u a t=some (x,a.breach.event) ∧ locked a.close t=true ∧
      (care a.review (record a.close t)=.unknown ∨ care a.review (record a.close t)=.no) ∧
      degree a (record a.close t)=none ∧
      a.events.any (force v a.breach (record a.close t))=false := by
  rw [burden_iff u v a t x h p w ok std,observed_iff,bearer_iff]
  unfold visible at w
  split at w
  · next vis => simp [h.1,p,diff,stamp,vis,w,std,attributed_iff,and_assoc,and_left_comm,and_comm]
  · contradiction

theorem diligenceBoth (r u v a t) (h : Regular a t) (p : a.breach.kind≠.none)
    (w : visible a.wrongful (record a.close t)=.yes)
    (ok : a.events.any (defective a.breach (record a.close t) v)=false)
    (std : standard u a.facts a.breach.event=.fault)
    (g : degree a (record a.close t)=none)
    (outside : a.events.any (force v a.breach (record a.close t))=false) :
    evaluate r u v a t=.diligent ↔ visible a.review.diligence (record a.close t)=.yes ∧
      visible a.review.allMeasures (record a.close t)=.yes := by
  by_cases c : care a.review (record a.close t)=.no
  · rw [←careAt,c]
    simp only [evaluate,interpreted]
    split
    · simp [resolve,h.1,h.2.1,p,w,ok,std,outside,c,responsibility]
      repeat' first | split | decide
    · rw [←literal u v a t,noConverse _ _ _ _ h p w ok std c g outside]
      split <;> simp
  · rw [sameUnless r u v a t c,←literal]
    exact diligence_iff u v a t h p w ok std g outside

namespace Trials
def delayed (date : Nat) (d : Finding) := {file false d d 8 with wrongful:=⟨day date,.yes⟩}
def inProof (date : Nat) (d : Finding) (t : Nat) :=
  let f := delayed date d
  (bearer .business f (day t),observedBearer .business f (day t),bearsBurden .business .text f (day t))

theorem dutyFirst :
    let p := breach.debt.debtor
    inProof 6 missing 3=(none,none,none) ∧
    inProof 6 missing 4=(some p,none,none) ∧
    inProof 6 missing 6=(some p,some (p,day 4),none) ∧
    inProof 6 missing 8=(some p,some (p,day 4),some p) ∧
    inProof 6 yes 8=(some p,some (p,day 4),none) ∧
    observedBearer .business (delayed 3 yes) (day 8)=none ∧
    inProof 3 missing 8=(some p,none,none) ∧
    bearsBurden .business .text {delayed 6 missing with
      breach:={breach with debt:={breach.debt with debtor:=breach.debt.creditor}}} (day 8)=none ∧
    bearer .business {delayed 4 yes with breach:={breach with kind:=.none}} (day 8)=none := by
  intro p; repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Fault
