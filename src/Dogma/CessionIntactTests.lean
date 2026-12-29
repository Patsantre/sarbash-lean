import Dogma.CessionOutcomeTests
import Dogma.CessionIntact
set_option autoImplicit false
set_option synthInstance.maxSize 2700
set_option maxHeartbeats 14800000
set_option maxRecDepth 23000
namespace Dogma.Cession.Mail.Outcomes.Tests
open Cession.Trials (m)
open Cession.Mail.Trials (bare u changeOf payAt letter inbox endDay)
def alien := {letter m 3 5 2 with sent:=⟨5,4⟩,addressed:=99}
def challenged (l : Letter) :=
  Outcomes.inspect bare (inbox (l::(mail 3).letters)) endDay (series 7 14)

def forDebtor := {alien with addressed:=2}
def oral := {forDebtor with written:=false}
def unchallenged := sampleAt 3 1 7 14

theorem unaffected :
    related .writing m alien=false ∧ sequenceOK (inbox [alien]) m endDay=true ∧
    result (challenged alien)=(some 7,some 7,none,some 23,none) ∧
    report (challenged alien)=[some (7,63,23,14,0),some (7,77,23,0,14)] ∧
    report (challenged {forDebtor with fromParty:=99})=report unchallenged ∧
    report (challenged {forDebtor with names:=5})=report unchallenged ∧
    report (challenged {forDebtor with specific:=false})=report unchallenged ∧
    report (challenged oral)=report unchallenged ∧
    result (Outcomes.inspect bare (inbox ((mail 3 2).letters++[alien])) endDay (series 6))=
      result twoTies := by decide

theorem stillInvalid :
    related .writing m forDebtor=true ∧ sequenceOK (inbox [forDebtor]) m ⟨5,1⟩=true ∧
    sequenceOK (inbox [forDebtor]) m ⟨5,2⟩=false ∧
    sequenceOK (inbox [oral] .writing) m endDay=true ∧
    sequenceOK (inbox [oral] .oralAlso) m endDay=false ∧
    report (challenged forDebtor)=[none] ∧
    report (Outcomes.inspect bare (inbox (oral::(mail 3).letters) .oralAlso) endDay (series 7 14))=[none] ∧
    result (challenged {forDebtor with sent:=⟨5,2⟩})=(some 7,some 7,some 0,some 23,some 77) := by decide
end Dogma.Cession.Mail.Outcomes.Tests
