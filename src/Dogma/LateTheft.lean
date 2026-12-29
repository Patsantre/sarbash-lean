import Dogma.AccidentRecordTests
import Dogma.LateCause
import Dogma.FaultGround


set_option autoImplicit false
namespace Dogma.Impediment.Delay.Theft
open Redress.Delay
open Redress (Fault.File)

structure Custody where
  item : Bond
  holder : Person
  occurred : Moment
  stolen : Redress.Fault.Finding
  review : Redress.Fault.Review
  deriving DecidableEq, Repr

def matched (e : Loss) (t : Moment) (p : Custody) :=
  p.item==e.b && p.holder==e.b.debtor && p.occurred==e.when &&
  e.when.through p.stolen.atTime && e.when.through p.review.diligence.atTime &&
  e.when.through p.review.allMeasures.atTime && Redress.Fault.visible p.stolen t==.yes &&
  Redress.Fault.care p.review t==.yes

theorem facts (e t p) : matched e t p=true ↔
    p.item=e.b ∧ p.holder=e.b.debtor ∧ p.occurred=e.when ∧
    e.when.through p.stolen.atTime=true ∧ e.when.through p.review.diligence.atTime=true ∧
    e.when.through p.review.allMeasures.atTime=true ∧ Redress.Fault.visible p.stolen t=.yes ∧
    Redress.Fault.visible p.review.diligence t=.yes ∧ Redress.Fault.visible p.review.allMeasures t=.yes := by
  simp [matched,Redress.Fault.proper,and_assoc]

def localFault (p : Custody) (t : Moment) :=
  Redress.Fault.responsibility .fault (Redress.Fault.care p.review t) none false false

def faultAt (e : Loss) (c : Calendar) (f : Redress.Fault.File) (t : Moment) :=
  if covers (stopped c e) ⟨0,1⟩ f.breach.event then
    some (Redress.Fault.resolve .business .text f t) else none

theorem guilty (e c f t z) : faultAt e c f t=some z ↔
    f.breach.event.earlier e.when=true ∧ covers c ⟨0,1⟩ f.breach.event=true ∧
    Redress.Fault.resolve .business .text f t=z := by
  rw [faultAt,Defects.if_result,affected];simp [and_assoc]

def assess (r u a e c f t l p) :=
  if matched e t p then (recordOf r u a e c f t l).map fun z =>
    (faultAt e c f t,localFault p t,z)
  else none

theorem storage (e t p) (h : matched e t p=true) : localFault p t=.diligent := by
  have q := ((Redress.Fault.proper ..).mpr ((facts ..).mp h).2.2.2.2.2.2.2)
  simp [localFault,q,Redress.Fault.responsibility]

theorem states (r u a e c f t l p i j z) :
    assess r u a e c f t l p=some (i,j,z) ↔ matched e t p=true ∧
    recordOf r u a e c f t l=some z ∧ faultAt e c f t=i ∧
    j=Redress.Fault.Result.diligent := by
  cases g : matched e t p
  · simp [assess,g]
  cases k : recordOf r u a e c f t l <;>
    simp [assess,g,k,storage e t p g,and_comm,and_left_comm,and_assoc,eq_comm]

theorem theftFirst (r u a e c f t l p i j z) (h : assess r u a e c f t l p=some (i,j,z))
    (early : e.when.through f.breach.event=true) : i=none ∧ z=(.ended,false,false,false,0) := by
  obtain ⟨_,q,rfl,_⟩ := (states ..).mp h
  have no : f.breach.event.earlier e.when=false := by
    rw [← Bool.not_eq_true,Moment.before_iff]
    rw [Moment.through_iff] at early
    omega
  have drop : covers (stopped c e) ⟨0,1⟩ f.breach.event=false := by
    rw [← Bool.not_eq_true,affected];simp [no]
  exact ⟨by simp [faultAt,drop],reverse _ _ _ _ _ _ _ _ _ early q⟩

theorem riskOnly (w c f t e l p b) (clean : matched e t p=true)
    (h : award w .liable c f t (casualty e 0 true) l=some b) :
    Redress.Fault.liable (localFault p t)=.no ∧
    Redress.Fault.liable (Redress.Fault.resolve .business .text f t)=.yes ∧
    f.breach.event.earlier e.when=true ∧
    award w .late c f t (casualty e 0 true) l=some b ∧
    combined w .liable c f t (casualty e 0 true) l ⟨0,1⟩=l.units := by
  obtain ⟨m,g⟩ := (stronger ..).mp h
  exact ⟨by rw [storage e t p clean];rfl,g,(whichBreach _ _ _ _ _ _ _ _ h).2.2.2.2.1,
    m,by simp [combined,overlapCost,h]⟩
end Dogma.Impediment.Delay.Theft
