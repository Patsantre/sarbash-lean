import Dogma.RiskGroupFile
import Dogma.RiskCreditorsTests
import Dogma.RiskSaleDocumentTests
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 26000000
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Tests
open Indemnify.Trials (loss window day remit)
open Group.Tests (text prior issuer claim ask)
open Sale.Tests (transfer participation)
def deed : Signed := ⟨⟨12,31,participation,text,.yes⟩,prior,.yes⟩
def fees := loss text 64 10000
def suit (k : Person) : Sale.Case :=
  ⟨transfer,participation,text,Trials.event text,issuer k,fees⟩
def payment := {remit 2 7998 with time:=⟨9,1⟩}
def file (k : Person) : File :=
  ⟨deed,some (claim k),prior,suit k,.no,window,[payment],⟨.yes,[]⟩⟩
def results (f : File) (s := Survival.Status.invalid) :=
  (run f (some (Survival.judgment s)) ⟨false,true⟩).map fun p =>
    (p.1,p.2.map fun r => r.2.2)
def due := some (7998,[some (Sale.Document.account 7998 8000)])
def denied := some (7998,[some (Sale.Document.account 7998 0)])
def late := {file 9 with evidence:=some {claim 9 with born:=day 4}}

theorem sameClaim :
    ask prior 9 (some (claim 9))=some 8000 ∧ ask prior 8 (some (claim 8))=some 8000 ∧
    Sale.amount window (suit 9) none=none ∧
    results (file 9)=due ∧ results (file 8)=due ∧
    results (file 9) .unformed=denied ∧ results late=denied ∧
    results {file 9 with evidence:=some {claim 9 with born:=day 3}}=denied ∧
    results {file 9 with evidence:=none}=some (7998,[none]) ∧
    results {file 9 with evidence:=some (claim 8)}=some (7998,[none]) ∧
    results {file 9 with evidence:=some {claim 9 with standing:=.unknown}}=some (7998,[none]) ∧
    results {file 9 with evidence:=some {claim 9 with standing:=.no}}=denied := by
  repeat' first | apply And.intro | rfl
def revised := {prior with scope:=.prior (day 2)}
theorem linked :
    results {file 9 with terms:=Group.Tests.named}=none ∧
    results {file 9 with terms:=revised,agreement:={deed with coverage:=revised}}=none ∧
    results {file 9 with agreement:={deed with confirmed:=.unknown}}=none ∧
    results {file 9 with facts:={suit 9 with base:={transfer with basis:=.injury}}}=none ∧
    results {file 9 with payments:=[remit 3 7998]}=none ∧
    results {file 9 with fromBreach:=.yes}=denied ∧
    results {file 9 with fromBreach:=.conflict}=none ∧
    results {file 9 with fromBreach:=.unknown}=
      some (7998,[some ⟨8000,7998,2,0⟩,some ⟨0,0,0,7998⟩]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Dossier.Group.SaleFile.Tests
