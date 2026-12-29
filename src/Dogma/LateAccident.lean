import Dogma.LateTrials
set_option autoImplicit false
namespace Dogma.Redress.Delay




inductive Boundary where | lossItself | independent deriving DecidableEq, Repr
def incident (x : Casualty) : Incident := ⟨x.debt,x.occurred,.missing⟩
def bears (w : Boundary) (u : Onset) (c : Calendar) (a : Fault.File) (t : Moment) (x : Casualty) :=
  shifted .exclusion u c a t x && (w==Boundary.lossItself || openAt c x.unit x.occurred)

theorem last (u c a t x) :
    (bears .lossItself u c a t x=true ∧ bears .independent u c a t x=false) ↔
    shifted .exclusion u c a t x=true ∧ openAt c x.unit x.occurred=false := by
  cases q : shifted .exclusion u c a t x <;> simp [bears,q]

def award (w u c a t x) (l : Loss) :=
  consequence (incident x) t l (bears w u c a t x)
theorem loss_iff (w u c a t x l b) :
    award w u c a t x l=some b ↔
    Interest (incident x) t l ∧ shifted .exclusion u c a t x=true ∧
    (w=.lossItself ∨ openAt c x.unit x.occurred=true) ∧
    l.id≠x.debt.key ∧ newDuty (incident x) l=b := by
  simp [award,cause,bears,incident,and_assoc]

def combined (w u c a t x l) (p : Part) :=
  overlapCost (delayLoss c p a t l).isSome (award w u c a t x l).isSome l.units
theorem limited (w u c a t x l p) : combined w u c a t x l p≤l.units :=
  (counted _ _ _).1

namespace Trials
open Fault.Trials (day)
def claimAt (w u d) :=
  ((award w u period (fault 2 false) (day 8) (lost d) (loss true)).map Bond.units)
theorem lastPosition :
    claimAt .independent .liable 4=some 40 ∧ claimAt .independent .liable 5=none ∧
    claimAt .lossItself .liable 5=some 40 ∧ claimAt .lossItself .liable 6=none ∧
    award .lossItself .liable period (fault 2 false) (day 8) (lost 4)
      {(loss true) with atTime:=day 3}=none ∧
    award .lossItself .liable period (fault 2 false) (day 8) (lost 4) (loss false)=none ∧
    combined .independent .liable period (fault 2 false) (day 8) (lost 4) (loss true) all=40 := by
  repeat' first | apply And.intro | rfl
def wireMoment (m : Moment) := {lost 3 with occurred:=m}
theorem blockedLoss (w u c a t) (x : Casualty) (h : prevents c x.unit x.occurred=true) :
    bears w u c a t x=false := by simp [bears,blockedNow _ _ _ _ _ h]
theorem startOfPause :
    let liability := fun m => bears .independent .late blink (fault 2 false) (day 8) (wireMoment m)
    liability ⟨3,0⟩=true ∧ liability ⟨3,1⟩=false ∧ liability ⟨3,2⟩=false ∧
    lateDebt blink 0 ⟨3,1⟩=false ∧ lateDebt blink 0 ⟨3,2⟩=true ∧
    bears .lossItself .late blink (fault 2 false) (day 8) (wireMoment ⟨3,1⟩)=false ∧
    bears .independent .late blink {(fault 2 false) with breach:=⟨sale,⟨3,2⟩,.missing⟩}
      (day 8) (wireMoment ⟨3,3⟩)=true := by
  repeat' first | apply And.intro | rfl

theorem independentNotice :
    let claim := fun r => special .autonomous base all (fault 2 false) (day 8) r (loss true)
    let alone := fun n => independently base all (fault 2 false) (day 8)
      ⟨sale,day n,day 4,.yes⟩ (loss true)
    claim (refusalAt 4 9)=none ∧ claim (refusalAt 3 8)=none ∧
    claim (refusalAt 4 1)=none ∧ (claim (refusalAt 4 8)).isSome=true ∧
    alone 3=none ∧ alone 9=none ∧ (alone 8).isSome=true ∧
    (total .autonomous base all (fault 2 false) (day 8) (refusalAt 4 9) (loss true)).map
      Bond.units=some 40 := by
  repeat' first | apply And.intro | rfl

def lostAt (c : Calendar) (p : Part) (n d : Nat) :=
  (independently c p (fault 2 false) (day 8) ⟨sale,day d,day n,.yes⟩ (loss true)).map Bond.units

theorem beforeReceipt :
    let half := {base with stops:=[(side 0,day 4)]}
    lostAt accepted all 3 8=some 40 ∧ lostAt accepted all 4 8=none ∧
    lostAt accepted all 7 8=none ∧ lostAt accepted all 3 2=none ∧
    lostAt half (side 0) 7 8=none ∧ lostAt half (side 1) 7 8=some 40 ∧
    lostAt half all 7 8=none ∧ lostAt (history 2 5 8) all 7 8=none ∧
    (delayLoss accepted all (fault 2 false) (day 8) (loss true)).map Bond.units=some 40 := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Redress.Delay
