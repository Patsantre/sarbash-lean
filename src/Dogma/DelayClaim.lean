import Dogma.DelayEdge
import Dogma.OrderMissed
import Dogma.FaultGround


set_option autoImplicit false
namespace Dogma.Redress.Delay.Edge
structure Record where
  breach : Incident
  portion : Part
  damage : Loss
  shown : Moment
  deriving DecidableEq, Repr

def ready (c : Calendar) (p : Part) (a : Fault.File) (t : Moment) (d : Record) :=
  d.breach==a.breach && d.breach.debt==c.debt && d.breach.event==c.due &&
  d.breach.kind==Breach.missing && d.portion==p && c.due.earlier d.damage.atTime &&
  d.damage.atTime.through d.shown && d.shown.through t && first c p t

def calculate (c : Calendar) (p : Part) (a : Fault.File) (t : Moment) (d : Record) :=
  if ready c p a t d then Fault.award .business .text a t d.damage else none

def Established (c : Calendar) (p : Part) (a : Fault.File) (t : Moment) (d : Record) :=
  d.breach=a.breach ∧ d.breach.debt=c.debt ∧ d.breach.event=c.due ∧
  d.breach.kind=.missing ∧ d.portion=p ∧ c.due.earlier d.damage.atTime=true ∧
  d.damage.atTime.through d.shown=true ∧ d.shown.through t=true ∧
  c.due.earlier t=true ∧ p.lo<p.hi ∧ p.hi≤c.debt.units ∧
  ∀ n, p.lo≤n → n<p.hi → openAt c n c.due=true ∧ paused c n c.due=false

theorem ready_iff (c p a t d) : ready c p a t d=true ↔ Established c p a t d := by
  simp [ready,Established,first_iff,and_assoc]

theorem claim (c p a t d b) : calculate c p a t d=some b ↔
    Established c p a t d ∧ Fault.liable (Fault.resolve .business .text a t)=.yes ∧
    Interest a.breach t d.damage ∧ d.damage.id≠a.breach.debt.key ∧ newDuty a.breach d.damage=b := by
  rw [calculate,Defects.if_result,ready_iff,Fault.attach]

theorem allGrades (c p a t d b) (ok : Fault.Ground.Record .text a t)
    (rule : Fault.standard .business a.facts a.breach.event=.fault)
    (known : ∃ g, Fault.Ground.observed a t=some g)
    (cons : Fault.Ground.effort a t=.unknown ∨ Fault.Ground.effort a t=.no)
    (ordinary : Fault.Ground.prevented .text a t=false) :
    calculate c p a t d=some b ↔ Established c p a t d ∧
    Interest a.breach t d.damage ∧ d.damage.id≠a.breach.debt.key ∧ newDuty a.breach d.damage=b := by
  have w := (Fault.Ground.culpable .business _ _ _ ok rule).mpr ⟨cons,known,ordinary⟩
  rw [claim,w]
  simp [Fault.liable]

open Actors.Work Actors.Work.Missed



theorem compare (x full e a b) (c p t d)
    (orderClaim : review x full e a=some b) (ordinary : x.law=.no)
    (same : d.damage=a.loss) (now : t=x.asOf)
    (course : Established c p a.file.file t d) :
    calculate c p a.file.file t d=some b := by
  have k := (address _ _ _ _ _ orderClaim).resolve_right (by simp [ordinary])
  obtain ⟨_,_,_,_,s,_,h⟩ := (review_iff ..).mp orderClaim
  obtain ⟨_,_,id,_,_,z,q,w,j⟩ := (Actors.supported ..).mp h
  have eq : ({a.loss with responsibleFor:=a.party} : Loss)=a.loss := by
    have u : a.loss.responsibleFor=a.party := id.trans k.2.symm
    rw [←u]
  rw [eq] at q j
  subst t
  rw [claim]
  refine ⟨course,z,?_,?_,?_⟩ <;> rwa [same]
end Dogma.Redress.Delay.Edge
