import Dogma.AccidentCover
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Dogma.Impediment.Delay
open Redress.Delay



theorem newPeriod (u e c f t) (stale : fromDelay e 0 true .late c f t=false)
    (free : paused c 0 e.when=false)
    (later : ∃ w, f.breach.event.through w=true ∧ w.earlier e.when=true ∧
      ∀ m, w.through m=true → m.earlier e.when=true → lateDebt c 0 m=true) :
    riskAt u e c f t=.unknown := by
  have h := (Interval.complete ..).mpr later
  simp [riskAt,another,stale,free,h]

theorem noMissedPeriod (r u a e c f t l v z ds)
    (s : suretyAt r u a e c f t l v z ds=some false)
    (stale : fromDelay e 0 true .late c f t=false) (free : paused c 0 e.when=false) :
    ¬∃ w, f.breach.event.through w=true ∧ w.earlier e.when=true ∧
      ∀ m, w.through m=true → m.earlier e.when=true → lateDebt c 0 m=true := by
  intro p
  have h := (noAssumption _ _ _ _ _ _ _ _ _ _ _ s).1
  rw [newPeriod u e c f t stale free p] at h
  contradiction

namespace Check
open Redress.Fault.Trials (day)
open Impediment.Trials (picture)
def short (finish : Moment) : Span := ⟨picture,⟨0,1⟩,⟨3,1⟩,finish,true,false⟩
def gap := {calendar with barriers:=[short ⟨3,2⟩]}
def restarted := {file with breach:={file.breach with event:=⟨3,2⟩}}
def stored (c : Calendar) f t :=
  recordOf .tieRemains .liable old (event 4) c f (day t) loss
def supportAfter (c : Calendar) f t :=
  suretyAt .oldEnds .liable old (event 4) c f (day t) loss {} ⟨picture,guarantee⟩ []
def overlapping := {gap with barriers:=[short ⟨3,3⟩,{short ⟨3,4⟩ with start:=⟨3,2⟩}]}
def setAt (k : Nat) := {file with breach:={file.breach with event:=⟨3,k⟩}}

theorem gapCase :
    riskAt .liable (event 4) gap file (day 7)=.unknown ∧
    riskAt .liable (event 4) gap file (day 8)=.unknown ∧
    supportAfter gap file 7=none ∧ supportAfter gap file 8=none ∧
    stored gap file 8=none ∧ stored gap restarted 7=none ∧
    stored gap restarted 8=some (.noPerformance,true,true,true,40) ∧
    supportAfter gap restarted 7=none ∧
    supportAfter gap {restarted with review:=excused.review} 8=some false ∧
    stored overlapping (setAt 3) 8=none ∧
    stored overlapping (setAt 4) 8=some (.noPerformance,true,true,true,40) ∧
    supportAfter {calendar with barriers:=[short ⟨4,0⟩]} file 8=some false ∧
    supportAfter {calendar with barriers:=[short ⟨4,1⟩]} file 8=some false := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Impediment.Delay
