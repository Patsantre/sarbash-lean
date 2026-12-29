import Dogma.LateDecision
import Dogma.WrongPay
import Dogma.ActorTrials
set_option autoImplicit false

namespace Dogma.Redress.Fault


theorem positiveRecord (u v a t) (h : liable (resolve u v a t)=.yes) :
    Regular a t ∧ a.breach.kind≠.none ∧ attributed a=true ∧
    a.wrongful.fact=.yes ∧ a.wrongful.atTime.through (record a.close t)=true := by
  have reg : Regular a t := by
    by_cases bad : (!a.breach.event.through t || a.close.any (·.earlier a.breach.event) ||
        invalidRecord a t)=true
    · simp [resolve,bad,liable] at h
    simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_true,Bool.not_eq_false] at bad
    exact ⟨bad.1.1,bad.1.2,bad.2⟩
  have b : a.breach.kind≠.none := by
    intro e; simp [resolve,reg.1,reg.2.1,reg.2.2,e,liable] at h
  have knownYes : visible a.wrongful (record a.close t)=.yes := by
    cases e : visible a.wrongful (record a.close t) <;>
      first | rfl | simp [resolve,reg.1,reg.2.1,reg.2.2,b,e,liable] at h
  unfold visible at knownYes
  split at knownYes
  · next obs =>
      refine ⟨reg,b,?_,knownYes,obs⟩
      have ok := reg.2.2
      cases e : attributed a <;> simp [invalidRecord,knownYes,e] at ok ⊢
  · contradiction

theorem consequenceObserved (u v a t l b) (h : award u v a t l=some b)
    (s : standard u a.facts a.breach.event=.fault) :
    observedBearer u a t=some (a.breach.debt.debtor,a.breach.event) := by
  obtain ⟨reg,w,f,x,p⟩ := positiveRecord _ _ _ _ ((attach ..).mp h).1
  obtain ⟨d,g⟩ := (attributed_iff ..).mp f
  rw [observed_iff,bearer_iff]
  exact ⟨⟨reg.1,w,d,x,s,rfl⟩,rfl,g,p⟩
end Dogma.Redress.Fault

namespace Dogma.Redress.Delay
theorem responsibilitySeen (v c i a t l b) (h : (decideOnce v c i a t l).remedy=some b)
    (s : Fault.standard .business a.facts a.breach.event=.fault) :
    a.breach.kind=.missing ∧
    Fault.observedBearer .business a t=some (a.breach.debt.debtor,a.breach.event) := by
  obtain ⟨_,_,k,f⟩ := (delay_iff ..).mp (uniqueAmount _ _ _ _ _ _ _ h)
  exact ⟨k,Fault.consequenceObserved _ _ _ _ _ _ f s⟩

namespace Trials
open Fault.Trials (day)
def onFile (a : Fault.File) :=
  let r := decideOnce .attached (history 2 5 8) letterCase a (day 8) (loss true)
  (r.exercised,r.remedy.map Bond.units,Fault.observedBearer .business a (day 8))
theorem separateFacts :
    let a := fault 2 false
    let b := fault 5 false
    onFile {a with wrongful:=⟨day 1,.yes⟩}=(true,none,none) ∧
    onFile {a with wrongful:=⟨day 2,.yes⟩}=(true,some 40,some (3,day 2)) ∧
    onFile a=(true,some 40,some (3,day 2)) ∧
    onFile {a with breach:={a.breach with kind:=.defective}}=(true,none,some (3,day 2)) ∧
    onFile {a with breach:={a.breach with kind:=.forbidden}}=(true,none,some (3,day 2)) ∧
    (delayLoss base all b (day 8) (loss true))=none ∧
    (delayLoss base all {b with wrongful:=⟨day 5,.yes⟩} (day 8) (loss true)).map Bond.units=some 40 ∧
    Fault.resolve .business .text {Actors.Trials.fault with wrongful:=⟨day 4,.yes⟩} (day 5)=.inconsistent ∧
    Fault.resolve .business .text Actors.Trials.fault (day 5)=.burden := by
  intro a b; repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Delay

namespace Dogma.Redress.WrongPay
theorem claimObserved (v s t b) (h : claim v s t=some b)
    (st : Fault.standard .business s.fault.facts s.fault.breach.event=.fault) :
    burdenAt v s t=some (s.fault.breach.debt.debtor,s.fault.breach.event) := by
  obtain ⟨⟨m,ok⟩,hist⟩ := (compensation ..).mp h
  obtain ⟨n,d,_,p,q,y,z,x,r⟩ := (past ..).mp hist
  exact (reported_iff ..).mpr ⟨m,ok,n,d,p,q,y,z,x,
    Fault.consequenceObserved _ .text _ _ s.harm b ((Fault.attach ..).mpr r) st⟩
end Dogma.Redress.WrongPay
