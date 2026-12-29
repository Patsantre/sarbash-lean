import Dogma.CommonShop
import Dogma.PerformanceCompletion
set_option autoImplicit false
namespace Dogma.Fulfilment
open CommonFrame




inductive Clock where | day | point
  deriving Repr, DecidableEq

def stamp (v : Clock) (m : Moment) : Moment :=
  match v with | .day => ⟨m.day,0⟩ | .point => m

def reaches (v : Clock) (a b : Moment) := (stamp v a).through (stamp v b)

theorem days (a b) : reaches .day a b=true ↔ a.day≤b.day := by
  simp [reaches,stamp,Moment.through_iff]; omega

structure Ban where
  clock : Clock
  start : Moment
  finish : Moment
  place : Key
  complete : Bool
  acts : List (Item Activity)

def actual (w : Ban) (t : Moment) :=
  w.acts.filter (fun a => reaches w.clock a.time t)

def hits (b : Bond) (w : Ban) (a : Item Activity) :=
  a.what.actor==b.debtor && a.what.object==b.object && a.what.place==w.place &&
  reaches w.clock w.start a.time && reaches w.clock a.time w.finish

def Breach (b : Bond) (w : Ban) (t : Moment) :=
  ∃ a∈w.acts, reaches w.clock a.time t=true ∧
    a.what.actor=b.debtor ∧ a.what.object=b.object ∧ a.what.place=w.place ∧
    reaches w.clock w.start a.time=true ∧ reaches w.clock a.time w.finish=true

theorem hit_iff (b w t) : (actual w t).any (hits b w)=true ↔ Breach b w t := by
  simp [actual,hits,Breach,List.mem_filter,List.any_eq_true,and_assoc]

def sound (b : Bond) (w : Ban) (t : Moment) :=
  b.debtor != b.creditor && b.units == 1 && b.conduct == .abstain &&
  reaches w.clock w.start w.finish && Trace.ordered (actual w t)

def Ready (b : Bond) (w : Ban) (t : Moment) : Prop :=
  b.debtor≠b.creditor ∧ b.units=1 ∧ b.conduct=.abstain ∧
  reaches w.clock w.start w.finish=true ∧ Trace.Admissible (actual w t)

theorem sound_iff (b w t) : sound b w t=true ↔ Ready b w t := by
  simp [sound,Ready,Trace.ordered_iff,and_assoc]

def progress (b : Bond) (w : Ban) (t : Moment) : Option Shop.State :=
  if sound b w t then some (
    if (actual w t).any (hits b w) then .violation
    else if !w.complete then .incompleteData
    else if !reaches w.clock w.start t then .upcoming
    else if !reaches w.clock w.finish t then .stillRunning
    else .completed)
  else none

def Finding (b : Bond) (w : Ban) (t : Moment) : Shop.State → Prop
  | .violation => Breach b w t
  | .incompleteData => ¬ Breach b w t ∧ w.complete=false
  | .upcoming => ¬ Breach b w t ∧ w.complete=true ∧ reaches w.clock w.start t=false
  | .stillRunning => ¬ Breach b w t ∧ w.complete=true ∧
      reaches w.clock w.start t=true ∧ reaches w.clock w.finish t=false
  | .completed => ¬ Breach b w t ∧ w.complete=true ∧
      reaches w.clock w.start t=true ∧ reaches w.clock w.finish t=true

theorem progress_iff (b w t s) :
    progress b w t=some s ↔ Ready b w t ∧ Finding b w t s := by
  simp only [progress,←sound_iff]
  cases sound b w t
  · simp
  · cases s <;> simp only [Finding,←hit_iff] <;>
      cases (actual w t).any (hits b w) <;> cases w.complete <;>
      cases reaches w.clock w.start t <;> cases reaches w.clock w.finish t <;> decide

theorem stopped {b w t} (h : Breach b w t) : progress b w t≠some .completed :=
  fun r => ((progress_iff ..).mp r).2.1 h

theorem cannotClose {b w t} (c : w.complete=false ∨ reaches w.clock w.finish t=false) :
    progress b w t≠some .completed := by
  intro h
  obtain ⟨_,_,q,_,s⟩ := (progress_iff ..).mp h
  simp [q,s] at c

theorem noAffirmative {b w t s} (h : progress b w t=some s) (a : Item Delivery) :
    b.direct a=false := by
  simp [Bond.direct,((progress_iff ..).mp h).1.2.2.1]

end Dogma.Fulfilment
