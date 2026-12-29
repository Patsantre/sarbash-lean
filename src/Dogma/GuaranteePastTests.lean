import Dogma.GuaranteeFormula
import Dogma.GuaranteeArithmetic
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
namespace Dogma.Guarantee.Revision.Calendar

namespace Trial
def before : Moment := ⟨12,1⟩
def future : Undertaking :=
  {bank with quantity:=.fromDay 13 (.fixed 80) (.observed 7)}
def proposal := {withdrawal with action:=.set 120}
def permit := {terms with powers:=[.amount]}
def estimate (f : Feed) :=
  pairAt future f proposal permit [9] letter .receipt before before .purpose .viaPrincipal none
def figures (d n : Nat) : Feed :=
  fun k day => if k=7 then if day=13 then some 100 else if day=d then some n else none else none
def flow (t : Moment) (n : Nat) (z : Option Approval) :=
  formulaAt future (figures t.day n) proposal permit [9] letter .receipt t t .purpose .directly z
def staticAt (t : Moment) (n : Nat) (z : Option Approval) :=
  pairAt future (figures t.day n) proposal permit [9] letter .receipt t t .purpose .directly z

theorem anyTomorrow (f : Feed) : estimate f=some ⟨80,some 80⟩ := by rfl

theorem prices :
    estimate silent=some ⟨80,some 80⟩ ∧
    estimate (record true 13 100)=some ⟨80,some 80⟩ ∧
    estimate (record true 13 90)=some ⟨80,some 80⟩ ∧
    staticAt ⟨14,1⟩ 90 none=some ⟨90,some 90⟩ ∧
    flow ⟨14,1⟩ 90 none=some ⟨90,some 90⟩ ∧
    staticAt ⟨14,2⟩ 90 none=some ⟨120,some 100⟩ ∧
    flow ⟨14,2⟩ 90 none=some ⟨120,some 90⟩ ∧
    flow ⟨15,1⟩ 90 (some ok)=some ⟨120,some 90⟩ ∧
    flow ⟨15,2⟩ 90 (some ok)=some ⟨120,some 100⟩ ∧
    flow ⟨15,2⟩ 90 (some {ok with extra:=50})=some ⟨120,some 110⟩ ∧
    flow ⟨15,2⟩ 130 none=some ⟨120,some 120⟩ ∧
    flow ⟨15,2⟩ 100 (some ok)=some ⟨120,some 110⟩ ∧
    flow ⟨21,1⟩ 100 (some ok)=none ∧
    pairAt future silent proposal permit [9] letter .receipt before ⟨12,0⟩
      .purpose .directly none=none := by
  repeat' first | apply And.intro | rfl

theorem recallNeedsNoNumber :
    assessed future silent withdrawal terms [9] [letter] ⟨14,2⟩ .receipt=none ∧
    recall future withdrawal terms [9] [letter] ⟨14,2⟩ .receipt=true ∧
    recall future withdrawal terms [9] [letter] ⟨14,1⟩ .receipt=false ∧
    recall future withdrawal terms [9] [letter] ⟨14,1⟩ .dispatch=true ∧
    recall future withdrawal terms [] [letter] ⟨14,2⟩ .receipt=false ∧
    recall future withdrawal terms [9] [] ⟨14,2⟩ .receipt=false ∧
    recall future proposal permit [9] [letter] ⟨14,2⟩ .receipt=false := by
  repeat' first | apply And.intro | rfl
end Trial

end Dogma.Guarantee.Revision.Calendar
