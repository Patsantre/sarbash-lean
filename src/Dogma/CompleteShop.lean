import Dogma.CompleteRestraint
set_option autoImplicit false
namespace Dogma.Fulfilment
open CommonFrame

def period (w : Watch) : Ban :=
  ⟨.day,⟨w.days.start,0⟩,⟨w.days.last,0⟩,w.place,w.complete,w.acts⟩

def close (w : Watch) : Moment := ⟨w.throughDay,0⟩

theorem calendar (b : Bond) (w : Watch) :
    Breach b (period w) (close w) ↔ Violation b.answer w := by
  simp only [period,close,Breach,Violation,Bond.answer,days]
  constructor
  · rintro ⟨x,e,t,a,k,m,i,j⟩; exact ⟨x,e,a,k,m,i,j,t⟩
  · rintro ⟨x,e,a,k,m,i,j,t⟩; exact ⟨x,e,t,a,k,m,i,j⟩

theorem findings (b : Bond) (w : Watch) (s) :
    Finding b (period w) (close w) s ↔ CommonFrame.Finding b.answer w s := by
  cases s <;> simp only [Finding,CommonFrame.Finding,calendar,←Bool.not_eq_true,days]
  all_goals simp [period,close,days] <;> omega

theorem shops (r : Shop.Record) (v : Shop.valid r=true) (s) :
    progress (Shop.restraint r.terms) (period (district r)) (close (district r))=some s ↔
    Shop.Correct r s := by
  obtain ⟨a,k,q⟩ := (Shop.ready_iff ..).mp v
  have m : Ready (Shop.restraint r.terms) (period (district r)) (close (district r)) := by
    have ord : Trace.Admissible (r.openings.map shopAct) :=
      (Trace.ordered_iff ..).mp ((sameOrder r.openings).trans ((Trace.ordered_iff ..).mpr q))
    refine ⟨a,rfl,rfl,(days ..).mpr k,Trace.ordered_subset ord _⟩
  rw [progress_iff,and_iff_right m,findings,←observed,sameObservation,Shop.assessment_iff]

theorem connected (r : Shop.Record) (v : Shop.valid r=true) (s) :
    progress (Shop.restraint r.terms) (period (district r)) (close (district r))=some s ↔
    restraint (store r.terms) (Shop.restraint r.terms).answer (district r)=some s := by
  rw [shops r v,retail,if_pos v,Option.some.injEq,Shop.assessment_iff]

end Dogma.Fulfilment
