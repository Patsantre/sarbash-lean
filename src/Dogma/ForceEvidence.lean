import Dogma.FaultJudgment
set_option autoImplicit false
namespace Dogma.Redress.Fault

theorem outside (i k) (e : Event) (h : e.cause≠Cause.external) : inIssue i k e=false := by
  simp [inIssue,h]

theorem unavailable (i k) (e : Event) (p : visible e.extraordinary k=.unknown)
    (q : visible e.unavoidable k=.unknown) (m : visible e.makesImpossible k=.unknown) :
    inIssue i k e=false := by
  simp [inIssue,p,q,m]

theorem canCount (v i t e) (g : force v i t e=true) :
    inIssue i t e=true := by
  obtain ⟨a,b,c,d,f,h,_⟩ := (force_iff ..).mp g
  have x : e.stop.all (i.event.earlier ·)=true := by
    cases s : e.stop with
    | none => rfl
    | some t => exact f t s
  simp [inIssue,a,b,c,d,x,h]

theorem discard (u v) (a : File) (t e) (p : inIssue a.breach (record a.close t) e=false) :
    resolve u v {a with events:=e::a.events} t=resolve u v a t := by
  have z : force v a.breach (record a.close t) e=false := by
    rw [←Bool.not_eq_true]
    intro h
    have := canCount _ _ _ _ h
    simp [p] at this
  have x : defective a.breach (record a.close t) v e=false := by simp [defective,p]
  simp [resolve,invalidRecord,attributed,degree,obstacleRows,p,List.filter,z,x]

theorem withoutFunds (u v) (a : File) (t) (e : Event) (p : e.cause=.funds) :
    resolve u v {a with events:=e::a.events} t=resolve u v a t :=
  discard _ _ _ _ _ (outside _ _ _ (by simp [p]))

theorem lateReport (u v) (a : File) (t) (e : Event)
    (x : (record a.close t).earlier e.extraordinary.atTime=true)
    (y : (record a.close t).earlier e.unavoidable.atTime=true)
    (z : (record a.close t).earlier e.makesImpossible.atTime=true) :
    resolve u v {a with events:=e::a.events} t=resolve u v a t := by
  have unseen (g : Finding) (p : (record a.close t).earlier g.atTime=true) :
      visible g (record a.close t)=.unknown := by
    have h : g.atTime.through (record a.close t)=false := by
      rw [←Bool.not_eq_true,Moment.through_iff]
      rw [Moment.before_iff] at p
      omega
    simp [visible,h]
  exact discard _ _ _ _ _ (unavailable _ _ _ (unseen _ x) (unseen _ y) (unseen _ z))
end Dogma.Redress.Fault
