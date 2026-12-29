import Dogma.FaultConsistent


set_option autoImplicit false
namespace Dogma.Redress.Fault.Proof
inductive Issue where | noFault | force deriving Repr, DecidableEq



def subject (u : View) (a : File) (t : Moment) (i : Issue) :=
  match i with
  | .noFault => observedBearer u a t
  | .force =>
    if a.breach.event.through t && a.breach.kind != .none && attributed a &&
        visible a.wrongful (record a.close t)==Evidence.yes
    then some (a.breach.debt.debtor,a.breach.event) else none

theorem holder (u a t p s) : subject u a t .force=some (p,s) ↔
    a.breach.event.through t=true ∧ a.breach.kind≠.none ∧
    a.breach.debt.debtor≠a.breach.debt.creditor ∧
    a.breach.event.through a.wrongful.atTime=true ∧
    a.wrongful.atTime.through (record a.close t)=true ∧ a.wrongful.fact=.yes ∧
    a.breach.debt.debtor=p ∧ a.breach.event=s := by
  by_cases k : a.wrongful.atTime.through (record a.close t)=true <;>
    simp [subject,attributed,visible,k,and_assoc]

theorem assigned (u v a t l b) (h : award u v a t l=some b) :
    subject u a t .force=some (a.breach.debt.debtor,a.breach.event) ∧
    (standard u a.facts a.breach.event=.fault →
      subject u a t .noFault=subject u a t .force) := by
  obtain ⟨reg,w,r,f,d⟩ := positiveRecord _ _ _ _ ((attach ..).mp h).1
  obtain ⟨x,y⟩ := (attributed_iff ..).mp r
  have z := (holder u a t a.breach.debt.debtor a.breach.event).mpr ⟨reg.1,w,x,y,d,f,rfl,rfl⟩
  exact ⟨z,fun q => (consequenceObserved _ _ _ _ _ _ h q).trans z.symm⟩

def riskBearer (u v a t) :=
  if resolve u v a t=Result.risk then subject u a t .force else none

theorem consequence (u v a t p s)
    (h : Regular a t) (k : a.breach.kind≠.none)
    (w : visible a.wrongful (record a.close t)=.yes)
    (ok : a.events.any (defective a.breach (record a.close t) v)=false)
    (std : standard u a.facts a.breach.event=.risk) :
    riskBearer u v a t=some (p,s) ↔
    subject u a t .force=some (p,s) ∧ care a.review (record a.close t)≠.conflict ∧
    degree a (record a.close t)=none ∧
    a.events.any (force v a.breach (record a.close t))=false ∧ locked a.close t=true := by
  have q : resolve u v a t=.risk ↔ care a.review (record a.close t)≠.conflict ∧
      degree a (record a.close t)=none ∧
      a.events.any (force v a.breach (record a.close t))=false ∧ locked a.close t=true := by
    simp [resolve,h.1,h.2.1,h.2.2,k,w,ok,std,business]
  by_cases m : resolve u v a t=.risk
  · simp [riskBearer,m,q.mp m]
  · simp [riskBearer,m,mt q.mpr m]

theorem repeated (u v a t) (h : aliases (obstacleRows a.breach (record a.close t) a.events)=true) :
    resolve u v a t=.inconsistent := by
  simp [resolve,invalidRecord,h]



inductive TimeOfFinding where | state | afterBreach deriving Repr, DecidableEq
def review (r : TimeOfFinding) (u v) (a : File) (t : Moment) :=
  if r==TimeOfFinding.afterBreach &&
      (obstacleRows a.breach (record a.close t) a.events).any (fun e => prematureFinding a.breach.event e.makesImpossible)
  then Result.inconsistent else resolve u v a t

theorem agree (r u v a t)
    (h : ∀ e ∈ obstacleRows a.breach (record a.close t) a.events, prematureFinding a.breach.event e.makesImpossible=false) :
    review r u v a t=resolve u v a t := by
  have g : (obstacleRows a.breach (record a.close t) a.events).any (fun e => prematureFinding a.breach.event e.makesImpossible)=false := by
    rw [←Bool.not_eq_true,List.any_eq_true]
    rintro ⟨e,j,q⟩
    simp [h e j] at q
  simp [review,g]
end Dogma.Redress.Fault.Proof
