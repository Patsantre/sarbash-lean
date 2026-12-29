import Dogma.CareFinding



set_option autoImplicit false
namespace Dogma.Redress.Fault.Allocation
inductive Reading where | general | matters | ordinary
  deriving Repr,DecidableEq

def useAt (r : Reading) (s : Standard) :=
  match r with
  | .general => true
  | .matters => s != Standard.risk
  | .ordinary => s == Standard.fault




def whenKnown (r : Reading) (u : View) (a : File) (t : Moment) :=
  if useAt r (standard u a.facts a.breach.event) then
    Proof.subject u a t .force else none

def Assigned (r : Reading) (u : View) (a : File) (t : Moment) (p : Person) (k : Moment) :=
  let s := standard u a.facts a.breach.event
  a.breach.event.through t=true ∧ a.breach.kind≠.none ∧
  a.breach.debt.debtor≠a.breach.debt.creditor ∧
  a.breach.event.through a.wrongful.atTime=true ∧
  a.wrongful.atTime.through (record a.close t)=true ∧ a.wrongful.fact=.yes ∧
  a.breach.debt.debtor=p ∧ a.breach.event=k ∧
    (r=.general ∨ (r=.matters ∧ s≠.risk) ∨ s=.fault)

theorem reading (r s) : useAt r s=true ↔
    r=.general ∨ (r=.matters ∧ s≠.risk) ∨ s=.fault := by
  cases r <;> cases s <;> decide

theorem assigned (r u a t p k) : whenKnown r u a t=some (p,k) ↔ Assigned r u a t p k := by
  have aux (w : Bool) (m : Option (Person × Moment)) :
      (if w then m else none)=some (p,k) ↔ m=some (p,k) ∧ w=true := by cases w <;> simp
  rw [whenKnown,aux,Proof.holder,reading]
  simp [Assigned,and_assoc]

theorem existing (u a t p k) : whenKnown .ordinary u a t=some (p,k) ↔
    observedBearer u a t=some (p,k) := by
  rw [assigned,observed_iff,bearer_iff]
  simp [Assigned,and_assoc,and_left_comm,and_comm]

theorem agree (r u a t p k) (s : standard u a.facts a.breach.event=.fault) :
    whenKnown r u a t=some (p,k) ↔ observedBearer u a t=some (p,k) := by
  rw [←existing,assigned,assigned]
  simp [Assigned,s]

theorem because (r u v a t x)
    (h : Regular a t) (p : a.breach.kind≠.none)
    (diff : a.breach.debt.debtor≠a.breach.debt.creditor)
    (stamp : a.breach.event.through a.wrongful.atTime=true)
    (w : visible a.wrongful (record a.close t)=.yes)
    (ok : a.events.any (defective a.breach (record a.close t) v)=false)
    (std : standard u a.facts a.breach.event=.fault) :
    bearsBurden u v a t=some x ↔
      whenKnown r u a t=some (x,a.breach.event) ∧ locked a.close t=true ∧
      (care a.review (record a.close t)=.unknown ∨ care a.review (record a.close t)=.no) ∧
      degree a (record a.close t)=none ∧
      a.events.any (force v a.breach (record a.close t))=false := by
  rw [agree _ _ _ _ _ _ std]
  exact adverse u v a t x h p diff stamp w ok std

theorem risk (u v a t l b) (s : standard u a.facts a.breach.event=.risk)
    (h : award u v a t l=some b) :
    whenKnown .general u a t=some (a.breach.debt.debtor,a.breach.event) ∧
    whenKnown .matters u a t=none ∧ whenKnown .ordinary u a t=none := by
  have m := (Proof.assigned _ _ _ _ _ _ h).1
  simp [whenKnown,s,useAt,m]

theorem responsible (r u v a t l b) (h : award u v a t l=some b)
    (s : standard u a.facts a.breach.event=.fault) :
    whenKnown r u a t=some (b.debtor,a.breach.event) := by
  obtain ⟨_,_,_,rfl⟩ := (attach ..).mp h
  rw [agree _ _ _ _ _ _ s]
  exact consequenceObserved _ _ _ _ _ _ h s

end Dogma.Redress.Fault.Allocation
