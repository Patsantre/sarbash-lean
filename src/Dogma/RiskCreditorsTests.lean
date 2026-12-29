import Dogma.RiskCreditors
import Dogma.RiskEvidenceTests
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
namespace Dogma.Indemnify.Dossier.Group.Tests
open Indemnify.Trials (day court window loss)
open Dossier.Tests (report main)
def text := {court with risk:=.other 123}
def prior : Term := ⟨text,123,.prior (day 3)⟩
def issuer (p : Person) := report text (.demand p .privatePerson 3)
def claim (p : Person) : Claim :=
  ⟨issuer p,⟨p+90,56,30,.agreement,3,p,.doAct,.money 1,20⟩,day 1,day 4,.yes⟩
def ask (a : Term) (p : Person) (x : Option Claim) :=
  decideOn a main (Trials.event text) window (issuer p) x [loss text 64 10000]
def named : Term := {prior with scope:=.named 9}
def afterSale := {(claim 8) with born:=day 4}

theorem who :
    ask prior 9 (some (claim 9))=some 8000 ∧ ask prior 8 (some (claim 8))=some 8000 ∧
    ask prior 9 (some (claim 8))=none ∧ ask prior 8 none=none ∧
    ask prior 8 (some {claim 8 with standing:=.unknown})=none ∧
    ask prior 8 (some {claim 8 with standing:=.no})=some 0 ∧
    ask named 9 none=some 8000 ∧ ask named 8 none=some 0 ∧
    ask {prior with scope:=.outside} 8 none=some 8000 ∧
    ask {prior with scope:=.outside} 2 none=some 0 ∧
    ask {prior with scope:=.outside} 3 none=some 0 := by
  repeat' first | apply And.intro | rfl

theorem date :
    ask prior 8 (some afterSale)=some 0 ∧
    ask {prior with scope:=.creditor} 8 (some afterSale)=some 8000 ∧
    ask prior 8 (some {claim 8 with born:=day 3})=some 0 ∧
    ask prior 8 (some {claim 8 with known:=day 31})=none ∧
    ask prior 8 (some {claim 8 with debt:={(claim 8).debt with debtor:=2}})=none ∧
    ask prior 8 (some {claim 8 with debt:={(claim 8).debt with creditor:=9}})=none ∧
    ask {prior with key:=124} 8 (some (claim 8))=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Dossier.Group.Tests
