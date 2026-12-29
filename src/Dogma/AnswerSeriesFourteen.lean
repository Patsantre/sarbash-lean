import Dogma.AnswerSeriesTests
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
namespace Dogma.Secondary.AnswerSeries.Tests
open Means Means.Instant Offset
open Dogma.Secondary.Trials (last cut call reply)
open Correspondence.Tests (note)
open Instant.Test (bank paid)
open Means.Instant.SeparateActs.Tests (Case make one three capped)
open Means.Instant.Several.ExtraSource (original sites)

def fraction (n : Nat) := sample afterTwo cut (messages 0 n) 14



theorem thresholds :
    figures (fraction 14) = some [[14,0,43,57,14,0,14,0,0]] ∧
    figures (fraction 15) = some [[15,0,43,57,14,0,15,0,1]] ∧
    possible .keep .uncovered (fraction 15) 1 = some true ∧
    possible .keep .uncovered (fraction 15) 2 = some false ∧
    threeWays (fraction 14) = blocked ∧
    threeWays (fraction 15) = (some .unknown,some .no,some .unknown) ∧
    threeWays (fraction 57) = (some .unknown,some .no,some .unknown) ∧
    threeWays (fraction 58) = (some .yes,some .no,some .yes) ∧
    figures (fraction 58) = some [[58,0,43,57,14,15,57,1,43]] := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.AnswerSeries.Tests
