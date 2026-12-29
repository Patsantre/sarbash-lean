import Dogma.RiskCauses
import Dogma.RiskTermsTests
import Dogma.RiskEvidenceTests
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 29000
namespace Dogma.Indemnify.Causes.Tests
open Trials (embargo ban loss window)
open Dossier.Tests (main permit report)
def terms := {embargo with rate:=.fraction 10000 none}
def one := loss terms 18 10
def two := loss terms 19 5
def file (e : Evidence) : File :=
  ⟨terms,main,ban,report terms (permit .yes),[⟨one,.no⟩,⟨two,e⟩],window,none⟩
def table (f : File) := assess .requireMethod f
def chosen (f : File) := (table f).map Prod.snd
def cap := {file .unknown with terms:={terms with rate:=.fraction 10000 (some 10)}}
def change (a : Loss) := {file .no with rows:=[⟨one,.no⟩,⟨a,.no⟩]}
def steps := {file .no with
  terms:={terms with rate:=.missing},
  extra:=some {Measure.Tests.written with steps:=⟨14,3,8⟩}}

theorem alternatives :
    chosen (file .yes)=[some 10] ∧ chosen (file .no)=[some 15] ∧
    chosen (file .conflict)=[] ∧
    (⟨[one,two],[]⟩,some 15) ∈ table (file .unknown) ∧
    (⟨[one],[two]⟩,some 10) ∈ table (file .unknown) ∧
    (⟨[one,two],[]⟩,some 10) ∈ table cap ∧ (⟨[one],[two]⟩,some 10) ∈ table cap ∧
    (table cap).length=2 ∧
    chosen {file .no with event:={ban with causedByBreach:=true}}=[] ∧
    chosen {file .no with event:={ban with separateBreach:=true}}=[some 15] := by
  repeat' first | apply And.intro | rfl | decide

theorem list :
    chosen (change {two with unit:=18})=[] ∧ chosen (change {two with id:=18})=[] ∧
    chosen (change {two with beneficiary:={two.beneficiary with recipient:=3}})=[] ∧
    chosen (change {two with restored:=5})=[some 10] ∧
    chosen (change {two with related:=false})=[] ∧
    chosen steps=[some 8] ∧ chosen {steps with rows:=(file .yes).rows}=[some 3] ∧
    chosen {steps with extra:=none}=[none] := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Causes.Tests
