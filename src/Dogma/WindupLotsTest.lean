import Dogma.WindupPropertyTrials
namespace Dogma.Windup.Disposal
open Trials
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
def twoLots := {inv with lots := [parcel,⟨92,2,.yes,.yes⟩], grants := [grant,{grant with item := 92, who := 7}]}
def other92 := {again with what := {again.what with object := .thing 92,recipient := 7}}
theorem twoLots_result :
    distribute twoLots issue = some (0,[92]) ∧
    distribute twoLots (issue ++ [again]) = none ∧
    distribute twoLots (issue ++ [other92]) = some (0,[]) ∧
    distribute twoLots (issue ++ [{other92 with what := {other92.what with recipient := 6}}]) = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Disposal
