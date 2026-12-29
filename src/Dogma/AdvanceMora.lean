import Dogma.AdvanceAtBreach
set_option autoImplicit false
namespace Dogma.ExchangeTime
open DemandTime DefaultTime


def owingLate (u : Basis) (x : Exchange) :=
  openDebt x.advance && due u x && !prevents x.advance

theorem consistent (x : Exchange) (h : x.agreedLast=none) :
    owingLate .independent x=debtorLate .with405 .presentation blank x.advance x.calls := by
  simp [owingLate,due,h,prevents,debtorLate]

theorem current_iff (u x) : owingLate u x=true ↔
    Open x.advance ∧ Past u x ∧ ¬(Mora x.advance ∧ x.advance.noOtherWay=true) := by
  simp [owingLate,prevents,open_iff,due_iff,← creditor_iff,and_assoc,not_and]
  cases h : creditorLate x.advance <;> simp [h]

def atPoint (x : Exchange) (s : Moment) :=
  {x with advance:={x.advance with cut:=s,paid:=x.advance.paid.filter (fun e => e.time.through s)}}

def incurred (u : Basis) (x : Exchange) (h : Consequence) (s : Moment) :=
  s.through x.advance.cut && joined x && owingLate u (atPoint x s) &&
    h.answerable && h.caused && decide (0<h.loss)
theorem accrued (u x h s) :
    incurred u x h s=true ↔ s.through x.advance.cut=true ∧ Connected x ∧
    Open (atPoint x s).advance ∧ Past u (atPoint x s) ∧
    ¬(Mora (atPoint x s).advance ∧ x.advance.noOtherWay=true) ∧
    h.answerable=true ∧ h.caused=true ∧ 0<h.loss := by
  simp [incurred,joined_iff,current_iff,and_assoc,atPoint]




inductive Defence where | absent | cooperation deriving DecidableEq, Repr
def choose (r : Defence) (v u x w n) :=
  may v u x w n && (r==.absent || !prevents x.advance)
theorem choose_iff (r v u x w n) : choose r v u x w n=true ↔
    may v u x w n=true ∧ (r=.absent ∨ ¬(Mora x.advance ∧ x.advance.noOtherWay=true)) := by
  simp [choose,prevents,← creditor_iff,not_and]
  cases h : creditorLate x.advance <;> simp [h]

theorem denied (u x v h) (s : ∀ d, Limit u x d →
    Mora (boundary x d) ∧ x.advance.noOtherWay=true) :
    damages u x h=false ∧ penalty v u x h=false := by
  have n : ¬DelayAtLimit u x := by
    rintro ⟨_,d,r,_,_,k⟩;exact k (s d r)
  simp [damages,penalty,show delay u x=false by simp [← Bool.not_eq_true,delay_iff,n]]

namespace MissedAdvance
def blocked := {twoSides 0 with advance:=noOrder,calls:=pair}
def assist (s : Moment) :=
  {blocked with advance:={noOrder with blocked:=[{missing with cured:=some s}]}}
def equipped := {harm with penaltyClause:=true}
theorem comparison :
    creditorLate blocked.advance=true ∧ owingLate .independent blocked=false ∧
    late .independent blocked=true ∧ delay .independent blocked=false ∧
    damages .independent blocked harm=false ∧ penalty .with328 .independent blocked equipped=false ∧
    choose .absent .with328 .independent blocked .decline 100=true ∧
    choose .cooperation .with328 .independent blocked .decline 100=false ∧
    damages .independent (assist ⟨9,0⟩) harm=true ∧
    damages .independent (assist ⟨9,1⟩) harm=false ∧
    owingLate .independent (assist ⟨9,1⟩)=true ∧
    incurred .independent (assist ⟨9,1⟩) harm ⟨9,0⟩=false ∧
    incurred .independent (assist ⟨9,1⟩) harm ⟨9,2⟩=true ∧
    incurred .independent (assist ⟨9,1⟩) harm ⟨10,1⟩=false ∧
    creditorLate unable=false ∧
    delay .independent {blocked with advance:=unable}=true ∧
    damages .independent {blocked with advance:={noOrder with blocked:=[{missing with fromTime:=⟨9,1⟩}]}}
      harm=true := by
  repeat' first | apply And.intro | rfl
end MissedAdvance
end Dogma.ExchangeTime
