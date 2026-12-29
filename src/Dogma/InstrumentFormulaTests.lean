import Dogma.InstrumentFormula
import Dogma.InstrumentEvidenceTests
import Dogma.GuaranteeAllKinds
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.End.Accord.Closing.Instrument.Variable.Tests
open Guarantee
def formula := {bank with quantity:=.fromDay 10 (.observed 7) (.fixed 100)}
def dispatch := {End.Accord.Trials.s with text:=formula}
def draft : End.Accord.Case :=
  {End.Accord.Trials.draft false with dispatch:=dispatch,requests:=[]}
def file : Closing.File :=
  ⟨{draft with marks:=[Issuance.sealed (page draft)]},none,none⟩
def sight : Shown := ⟨1,page file.source,.yes,⟨15,1⟩⟩
def atDate (day k : Nat) := {file.source with cut:=⟨day,k⟩}
theorem split :
    Instrument.decideEnd .term file (some sight)=(none,none,none) ∧
    answer .term file (some sight)=(some false,some true,none) ∧
    answer .term file (some {sight with original:=.no})=(some false,some false,none) ∧
    answer .term file (some {sight with original:=.unknown})=(some false,none,none) ∧
    answer .term file none=(some false,none,none) ∧
    security (atDate 2 0) sight.paper=none ∧ security (atDate 2 1) sight.paper=some false ∧
    amount (atDate 2 1) silent=some .unresolved ∧
    amount (atDate 2 1) (Guarantee.record true 2 85)=some (.nominal 85) ∧
    amount (atDate 9 9) silent=some .unresolved ∧
    amount (atDate 10 0) silent=some (.nominal 100) ∧
    amount file.source silent=some (.nominal 100) := by
  repeat' first | apply And.intro | rfl

def denied := {file with source:={file.source with marks:=[]}}
theorem separate :
    answer .term denied (some sight)=(none,none,none) ∧
    answer .term file (some {sight with person:=2})=(some false,none,none) ∧
    answer .term file (some {sight with whenSeen:=⟨15,0⟩})=(some false,none,none) ∧
    answer .term file (some {sight with paper:=page (Example.account 28).source})=
      (some false,none,none) ∧
    answer .term (Example.account 27) Example.shown=(some false,some true,some false) ∧
    answer .term (Example.account 28) Example.shown=(some false,some true,some true) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.End.Accord.Closing.Instrument.Variable.Tests
