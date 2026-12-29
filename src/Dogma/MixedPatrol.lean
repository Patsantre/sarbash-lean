import Dogma.MixedLamps
set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Lamps


def separate (x : Case) (t : Moment) (ys : Money.Payments) :=
  let ps := Money.visible t ys
  EventKeys.disjoint x.installed ps && EventKeys.disjoint (x.patrol.map Actors.Tasks.Cause.Row.event) ps
def ask (x : Case) (s : Option Scale) (n : Nat) (t : Moment) (ys : Money.Payments) :=
  if physical x && confirmed x && separate x t ys then
    Money.collect rule (dossier x) ⟨s,none⟩ (only n) t ys
  else []
theorem court (x s n t ys e q z) : (e,q,z)∈ask x s n t ys ↔
    Physical x ∧ Finding x ∧ separate x t ys=true ∧
    Money.Admissible (dossier x) t ys ∧ (e,q)∈result x ∧
    DivisionOf q ⟨s,none⟩ x.loss.units (only n) ∧
    ∃ u,Received (Money.debt (dossier x)) t ys u ∧
      Money.amount (dossier x) (only n) u=z := by
  have w : (dossier x).assessment.facts=facts x := rfl
  have y : (dossier x).loss=x.loss := rfl
  cases h : physical x <;> cases k : confirmed x <;> cases a : separate x t ys <;>
    simp only [ask,h,k,a,offer,←setting,←examined] <;> simp
  rw [Money.record,w,y,and_assoc]

theorem allActs (x s n t ys e q z) (k : (e,q,z)∈ask x s n t ys) :
    ∃ p∈x.patrol,Actors.Tasks.Cause.Made .separate x.jobs x.file.breach
        (Fault.record x.file.close x.hearing) p ∧
      x.jobs.kind p.event.what.actor=.human ∧
      x.file.breach.debt.debtor≠p.event.what.actor := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,b,g⟩,_⟩ := (court ..).mp k
  obtain ⟨r,_⟩ := (Actors.Tasks.Cause.consequence ..).mp g
  obtain ⟨p,m,w⟩ := r.2.2
  have a := (Actors.Tasks.own ..).mpr w.2.2.2.1
  have u := Actors.Tasks.human _ _ _ _ _ a
  exact ⟨p,m,w,u.1,Ne.symm u.2.1⟩

theorem splitLoss (x s n t ys e q z) (k : (e,q,z)∈ask x (some s) n t ys)
    (m : q.jointAct=.must) :
    0<n ∧ n<x.loss.units ∧ 0<s.denominator ∧
      n*s.denominator=x.loss.units*s.numerator ∧
      z.further=n ∧ z.unpaid=x.loss.units-n-volume (Money.debt (dossier x)) t ys := by
  obtain ⟨_,_,_,_,_,g,u,r,rfl⟩ := (court ..).mp k
  obtain ⟨p,w,j⟩ := (standalone _ _ _ _ m).mp ((limited ..).mpr g)
  obtain ⟨a,b⟩ := j s rfl p
  rw [(received_iff ..).mpr r]
  refine ⟨p,w,a,b,?_,?_⟩ <;>
    simp [Money.amount,only,remainder,removed,covered,account,dossier] <;> omega
end Dogma.Redress.Shared.Division.Lamps
