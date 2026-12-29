import Dogma.AccidentRecordTests
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Impediment.Delay
open Redress.Delay



def suretyAt (r u a e c f t l v z ds) := do
  let _ ← recordOf r u a e c f t l
  support r a e t ⟨fromDelay e 0 true u c f t,false,false⟩ v z ds
    (fun i => openAt c i e.when) 0

theorem noAssumption (r u a e c f t l v z ds)
    (h : suretyAt r u a e c f t l v z ds=some false) :
    riskAt u e c f t=.no ∧ z.original=a.b ∧ z.surety.lender=a.b.creditor ∧
    openAt c 0 e.when=true ∧ Later a e t := by
  simp only [suretyAt,bind,Option.bind_eq_some,specificCause] at h
  obtain ⟨y,q,b,_,p,_,_,_,_,_,_,d,_,_,_,o,_,j⟩ := h
  have k := (determined _ _ _ _ _ _ _ _ _ q).1
  have n : riskAt u e c f t ≠ .yes := fun x =>
    Bool.noConfusion (((shiftKnown ..).mp x).symm.trans d)
  exact ⟨by simpa [known,n] using k,b,p,o,j⟩

theorem suspension (r a e c f t l)
    (p : fromDelay e 0 true .late c f t=true)
    (h : statusAt f t=.unknown ∨ statusAt f t=.conflict) :
    recordOf r .liable a e c f t l=none := by
  cases x : recordOf r .liable a e c f t l with
  | none => rfl
  | some z =>
    have q := (determined _ _ _ _ _ _ _ _ _ x).1
    rcases h with d|d <;> simp [known,riskAt,p,d] at q

namespace Check
open Redress.Fault.Trials (day)
open Impediment.Trials (picture)
def lossFour := {loss with atTime:=day 4}
def result (f : Redress.Fault.File) (d t : Nat) (u := Onset.liable) :=
  recordOf .tieRemains u old (event d) calendar f (day t) lossFour
def guaranty (f : Redress.Fault.File) (d t : Nat) :=
  suretyAt .oldEnds .liable old (event d) calendar f (day t) lossFour {} ⟨picture,guarantee⟩ []
def conflict := {file with wrongful:={file.wrongful with fact:=.conflict}}
def excused := {file with review:=(Redress.Delay.Trials.fault 3 true).review}

theorem pending :
    riskAt .liable (event 4) calendar file (day 7)=.unknown ∧
    riskAt .late (event 4) calendar file (day 7)=.yes ∧
    riskAt .liable (event 4) calendar conflict (day 7)=.conflict ∧
    result file 4 7=none ∧ result file 4 7 .late=none ∧
    result conflict 4 7=none ∧ result conflict 4 8=none ∧
    result file 4 8=some (.noPerformance,true,true,true,40) ∧
    result excused 4 7=some (.ended,false,false,false,0) ∧
    result file 1 7=some (.ended,false,false,false,0) ∧
    guaranty file 4 7=none ∧ guaranty conflict 4 7=none ∧
    guaranty file 4 8=none ∧ guaranty file 1 7=some false ∧
    guaranty excused 4 7=some false := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Impediment.Delay
