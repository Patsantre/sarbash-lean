import Dogma.WindupLateBondTests
namespace Dogma.Windup.Duty.LateBond
open Trials
set_option maxRecDepth 11000
set_option maxHeartbeats 2700000
theorem eight :
    (read (packet 8) receipt receipt g).bind Report.guarantee =
      some ⟨⟨8,2,some {debt with units:=2}⟩,2,.inProcess⟩ ∧
    (read (packet 8) receipt receipt g).bind Report.lapsedAt = none ∧
    read (packet 8) issue receipt g = read ten issue receipt g ∧
    (read ten receipt receipt {g with permission:=.unknown}).bind Report.lapsedAt=none ∧
    (read ten receipt receipt g).bind Report.lapsedAt=some receipt := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Duty.LateBond
