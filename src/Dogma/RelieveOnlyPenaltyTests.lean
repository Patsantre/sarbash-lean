import Dogma.RelieveOnlyPenalty
import Dogma.RelieveOptionsTests
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 22000
namespace Dogma.Redress.Cap.Relieve.OnlyPenalty.Check
open Relieve.Tests (occurrence priorDate laterDate policy)

def lone : Case :=
  {Relieve.Tests.both with losses:=false,file:={Relieve.Tests.both.file with
    loss:={Relieve.Tests.both.file.loss with units:=0},
    entry:={Relieve.Tests.both.file.entry with actual:=0,profit:=0}}}
def ask (h : Case) (e := Evidence.yes) := inspect h e .author .part policy

theorem history :
    ready lone=true ∧ charge lone=60 ∧ original lone=0 ∧
    Forfeit.pair .business .text lone.title (day lone) lone.file.cut lone.file.loss=(.yes,none) ∧
    evaluate lone .author .part policy=none ∧
    evaluate (redated lone priorDate) .author .part policy=none ∧
    ask (redated lone priorDate)=some ⟨0,60,true,false,true⟩ ∧
    ask (redated lone occurrence)=none ∧
    ask (redated lone laterDate)=some ⟨0,0,true,false,false⟩ ∧
    ask {lone with penalty:=some 17}=some ⟨0,17,true,false,false⟩ ∧
    ask {lone with penalty:=some 61}=some ⟨0,60,true,false,false⟩ := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    ask lone .unknown=none ∧ ask lone .conflict=none ∧ ask lone .no=none ∧
    ask {lone with vote:=.unknown}=none ∧ ask {lone with vote:=.no}=some ⟨0,60,true,false,false⟩ ∧
    ask {lone with actor:=4}=none ∧ ask {lone with fineBar:=true}=some ⟨0,60,true,false,false⟩ ∧
    ask {lone with suit:={lone.suit with limits:=[.law]}}=some ⟨0,0,false,false,false⟩ ∧
    ask {lone with file:={lone.file with loss:={lone.file.loss with obligation:=28}}}=none ∧
    ask {lone with file:={lone.file with entry:={lone.file.entry with profit:=1}}}=none ∧
    ask {lone with file:={lone.file with facts:={lone.file.facts with grade:=none}}}=none ∧
    ask {Relieve.Tests.both with losses:=false} .no=some ⟨80,0,true,false,false⟩ ∧
    ask {Relieve.Tests.both with losses:=false} .yes=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Cap.Relieve.OnlyPenalty.Check
