import Dogma.PartialRate
import Dogma.PartialPriceTests
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
namespace Dogma.Injury.Price.Partial.Tests
open Trials (q)
def newRate (n : Nat) := {site with quotes:=[q 7 5 n,q 7 6 6]}
def conflict := {site with quotes:=q 7 5 10::site.quotes}

theorem value :
    (newRate 10).link=site.link ∧
    check site=[(2,7,.priced 5 10,7,.priced 6 6)] ∧
    check (newRate 5)=check site ∧
    check (newRate 10)=[(1,7,.priced 10 10,7,.priced 6 12)] ∧
    check conflict=[] ∧
    check {site with quotes:=(q 7 6 8)::site.quotes}=[(2,7,.priced 5 10,7,.inconsistent)] ∧
    check {site with quotes:=(q 7 4 10)::site.quotes}=check site := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Price.Partial.Tests
