import Dogma.GuaranteePleas
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace Dogma.Guarantee.Autonomy.Pleas.Example
open Certificate (Paper)
def original : Paper := ⟨{bankDoc with quantity:=some (.fixed 60),relatedAgreements:=[7]},none⟩
def own : Paper := ⟨{original.text with requiredFacts:=[19]},none⟩
def breach : Plea := ⟨19,.main,7,.yes,true⟩
def other : Plea := ⟨20,.internal,8,.yes,false⟩
def denied := {breach with failure:=.no}
def unclear := {breach with failure:=.unknown}
def test (d : Paper) (xs : List Plea) (v := Reading.text) :=
  checked v d xs 3 [Issuance.sealed d] .yes Intake.sent ⟨3,2⟩

theorem conditions :
    test original [breach,other]=some [(false,60)] ∧
    test original [breach,other] .borrowed=some [(true,0)] ∧
    test own [breach,other]=some [(true,0)] ∧
    test own [breach,other] .strictOrigin=some [(false,60)] ∧
    test own [{breach with source:=.own},other] .strictOrigin=some [(true,0)] ∧
    test own [denied,other]=some [(false,60)] ∧
    test own [other,unclear]=some [(false,60),(true,0)] ∧
    test original [unclear,other]=some [(false,60)] ∧
    test own []=some [(false,60)] ∧
    checked .text own [breach] 3 [Issuance.sealed original] .yes Intake.sent ⟨3,2⟩=none := by
  repeat' first | apply And.intro | rfl

theorem repeated :
    test own [unclear,breach]=some [(true,0)] ∧
    test own [unclear,denied]=some [(false,60)] ∧
    test own [unclear,unclear]=some [(false,60),(true,0)] ∧
    test own [denied,breach]=some [] ∧ test own [breach,denied]=some [] ∧
    test own [denied,{breach with source:=.internal}]=some [] ∧
    test own [breach,{other with failure:=.conflict}]=some [] ∧
    test own [{other with key:=19},denied]=some [] ∧
    test own [other,denied]=some [(false,60)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Autonomy.Pleas.Example
