import Dogma.SuretySpan
import Dogma.SuretyOrderTests
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 7500000
namespace Dogma.Personal.Period.Span.Check
open Days Year.Ordered Year.Ordered.Probe
def dueAt : Moment := ⟨jan.serial+120,2⟩
def floating : Contract := ⟨late,.demand dueAt,none⟩
def indefinite := {floating with original:=.indefinite dueAt}
def explicit := {floating with own:=some (jan.serial+1000)}
def writ (d : Nat) (p:=3) := Event.step (petition d p)
def review (b : Contract) (xs : List Event) (v:=Settings.mk false true false) (d:=1100)
    (c:=cal false) := live c v true b xs (jan.serial+d)
def closed : Obligations.PerformanceTerm.Calendar := {closedDays:=[jan.serial+789]}
def appeal := Event.judgment ⟨jan.serial+1050,1⟩
def act (d : Nat) (k : Year.Action) : Event :=
  .step ⟨{Year.Test.suit d with kind:=k},3⟩

theorem leap :
    bound (cal false) {} floating=jan.serial+789 ∧
    bound closed {} indefinite=jan.serial+790 ∧
    review floating [] {} 788=true ∧ review floating [] {} 789=false ∧
    review floating [writ 789]=true ∧ review indefinite [writ 789]=true ∧
    review floating [writ 790]=false ∧ review floating [writ 790] {} 1100 closed=true ∧
    review floating [writ 120 1]=false ∧ review floating [writ 120 2]=false ∧
    review floating [writ 120 3]=true ∧ review floating [writ 119]=false ∧
    review floating [.step ⟨{Year.Test.suit 789 with against:=7},3⟩]=false ∧
    review floating [.step ⟨{Year.Test.suit 789 with main:=12},3⟩]=false ∧
    review floating [act 500 .letter,act 510 .recognition,act 515 .suspension,
      act 790 .restore,act 791 .renewal,appeal]=false := by
  repeat' first | apply And.intro | rfl

theorem difference :
    review explicit [] {} 900=true ∧ review explicit [] cap 900=false ∧
    review floating [] {} 900=false ∧ review floating [] cap 900=false ∧
    review explicit [appeal,writ 1000]=true ∧ review explicit [appeal,writ 1001]=false ∧
    review explicit [appeal,writ 1000] absolute=false ∧
    review explicit [appeal,writ 789] cap=true ∧
    review explicit [appeal,writ 789] double=false ∧
    review explicit [appeal,writ 790] cap=false ∧
    review {explicit with own:=some (jan.serial+700)} [writ 701] cap=false ∧
    review {explicit with own:=some (jan.serial+700)} [writ 700] cap=true ∧
    review ⟨regular,.known,none⟩ [writ 424,appeal]=true ∧
    review ⟨regular,.known,none⟩ [writ 425,appeal]=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Period.Span.Check
