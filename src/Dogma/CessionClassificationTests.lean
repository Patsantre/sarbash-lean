import Dogma.CessionClassification
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Cession.Warranty.Classification.Tests
open Cession.Trials (m)
open Warranty.Trials (finding broken)
def who (s : Scope) (v : Voice) (xs : List Finding)
    (seen := 8) (accepted : List Key := []) (allowed := true) :=
  (notes m xs 7 seen accepted allowed s v).map fun x =>
    (x.applicant,x.target,x.head,x.cause)

def title := finding .authority
def defence := finding (.objection 13)
theorem readings :
    who .narrow .printed [broken,title] =
      [(6,2,.invalid,.foundational 87),(6,3,.separateCondition,.authority)] ∧
    who .broad .printed [broken,title] =
      [(6,2,.invalid,.foundational 87),(6,2,.invalid,.authority)] ∧
    who .narrow .context [broken,title] =
      [(6,3,.invalid,.foundational 87),(6,3,.separateCondition,.authority)] ∧
    who .broad .context [broken,title] =
      [(6,3,.invalid,.foundational 87),(6,3,.invalid,.authority)] ∧
    who .broad .context [broken,title] 7 = [(6,3,.invalid,.authority)] ∧
    who .broad .context [broken,title] 6 = [] ∧
    who .broad .context [] = [] := by
  repeat' first | apply And.intro | rfl

theorem limits :
    who .broad .context [{title with actor:=2}] = [] ∧
    who .broad .context [{title with established:=false}] = [] ∧
    who .broad .context [{title with attributable:=false}] = [] ∧
    who .broad .context [{title with assignment:={m with next:=9}}] = [] ∧
    who .broad .context [defence,title] 8 [13]=[(6,3,.invalid,.authority)] ∧
    who .broad .context [defence] 8 [13] false=[(6,3,.invalid,.objection 13)] ∧
    who .narrow .context [defence] 8 [14]=[(6,3,.separateCondition,.objection 13)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Warranty.Classification.Tests
