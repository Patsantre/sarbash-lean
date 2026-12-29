import Dogma.RelieveOptionsTests
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 16000
namespace Dogma.Redress.Cap.Relieve.Tests


def edges : Case :=
  {limitBoth with file := {limitBoth.file with terms := clause laterDate 79},penalty:=some 0}

theorem separate :
    ask edges=some ⟨79,0,true,false,false⟩ ∧
    ask {edges with fineBar:=true}=some ⟨79,60,true,false,false⟩ ∧
    ask {edges with penalty:=some 61}=some ⟨79,60,true,false,false⟩ ∧
    ask {edges with episode:=some ⟨4,3⟩}=some ⟨80,60,true,false,false⟩ ∧
    ask (redated edges priorDate)=some ⟨80,60,true,false,true⟩ ∧
    ask (redated edges occurrence)=none ∧
    ask {edges with vote:=.unknown}=none ∧
    ask {edges with losses:=false}=some ⟨80,0,true,false,false⟩ ∧
    ask {edges with vote:=.no}=some ⟨80,60,true,false,false⟩ := by
  repeat' first | apply And.intro | rfl


theorem notTotal : ¬Reaches 79 60 80 ∧ 80≤79+60 := by
  simp [Reaches]
end Dogma.Redress.Cap.Relieve.Tests
