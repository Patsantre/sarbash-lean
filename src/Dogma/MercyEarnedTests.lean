import Dogma.MercyEarnedClose
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace Dogma.MercyEvent.Earned.Cases
open MercyEvent.Tests
open Redress.Fault.Trials (day)
def ceiling (k : Nat) : History :=
  let x := cash.claim.page
  let q := {draft 100 with tariff:=⟨100,0,some k⟩}
  {cash with claim:={cash.claim with page:={x with papers:={x.papers with draft:=some q}}}}
def yes := Event.express MercyEvent.Tests.pact []
def no := Event.express refused []

theorem maximum :
    valid (ceiling 110)=false ∧ evaluate (ceiling 110) yes=none ∧
    amount (ceiling 110).claim=some 100 ∧
    example132 (ceiling 110) yes atReceipt=some ⟨.pact (day 6),100,25,0,30,45⟩ ∧
    example132 (ceiling 100) yes atReceipt=example132 cash yes atReceipt ∧
    example132 (ceiling 90) yes atReceipt=some ⟨.pact (day 6),90,25,0,30,35⟩ ∧
    example132 (ceiling 90) no atReceipt=some ⟨.refused (day 6),90,25,0,0,65⟩ ∧
    example132 (ceiling 90) (.amount offer) atReceipt=some ⟨.total (day 6),90,25,20,0,45⟩ ∧
    example132 (ceiling 90) yes {atReceipt with atTime:=day 7}=none ∧
    settle (ceiling 90) (.express early [])=none := by
  repeat' first | apply And.intro | rfl

def agree (k : Nat) := Earned.pact (ceiling k) MercyEvent.Tests.pact []
theorem last :
    agree 56=some ⟨.pact (day 6),56,25,0,30,1⟩ ∧
    settle (ceiling 55) yes=none ∧
    agree 55=some ⟨.pact (day 6),55,25,0,30,0⟩ ∧
    Earned.pact (ceiling 55) refused []=some ⟨.refused (day 6),55,25,0,0,30⟩ ∧
    agree 54=none ∧ agree 25=none ∧ agree 0=none ∧
    Earned.pact (ceiling 55) {MercyEvent.Tests.pact with id:=38} []=none ∧
    Earned.pact {ceiling 55 with payments:=[pay 25,pay 25]} MercyEvent.Tests.pact []=none := by
  repeat' first | apply And.intro | rfl

end Dogma.MercyEvent.Earned.Cases
