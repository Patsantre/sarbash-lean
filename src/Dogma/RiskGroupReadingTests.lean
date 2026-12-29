import Dogma.RiskGroupReading
import Dogma.RiskGroupFileTests
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 25000000
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Reading.Tests
open Group.Tests (claim text prior)
open SaleFile.Tests (file suit deed)
def observed (f : File) (s := Survival.Status.invalid) :=
  (read f (some (Survival.judgment s)) ⟨false,true⟩).map fun p =>
    (p.1,p.2.1,p.2.2.map fun r => r.2.2.map fun z => (z.granted,z.remains,z.surplus))
def missing := {file 9 with evidence:=none}
def bad := {text with ownValid:=false}
def excluded := {missing with terms:={prior with text:=bad},facts:={suit 9 with terms:=bad},agreement:={deed with original:={deed.original with clause:=bad},coverage:={prior with text:=bad}}}
def negative := some (7998,Evidence.unknown,[some (0,0,7998)])

theorem doubtful :
    observed (file 9)=some (7998,.yes,[some (8000,2,0)]) ∧
    observed missing=some (7998,.unknown,[none]) ∧
    observed {missing with fromBreach:=.yes}=negative ∧
    observed missing .unformed=negative ∧
    observed excluded=negative ∧
    observed {missing with fromBreach:=.unknown}=some (7998,.unknown,[none,some (0,0,7998)]) ∧
    observed {missing with fromBreach:=.conflict}=none ∧
    observed {missing with evidence:=some {claim 9 with standing:=.conflict},fromBreach:=.yes}=
      some (7998,.conflict,[none]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Dossier.Group.SaleFile.Reading.Tests
