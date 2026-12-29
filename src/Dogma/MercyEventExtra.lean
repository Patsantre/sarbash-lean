import Dogma.MercyEventTests
set_option autoImplicit false
namespace Dogma.MercyEvent.Tests
open Redress.Fault.Trials (day)
def changed : History := {h with payments:=[pay 26]}
theorem changeOne : evaluate changed (.express pact [])=some ⟨.pact (day 6),100,26,0,30,44⟩ ∧
    evaluate changed (.amount remainder)=some ⟨.rest (day 6),100,26,4,0,70⟩ ∧
    collect changed declined=some 74 := by
  repeat' first | apply And.intro | rfl
end Dogma.MercyEvent.Tests
