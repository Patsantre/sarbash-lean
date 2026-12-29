import Dogma.ForfeitAbsence
import Dogma.ForfeitConsensusTests
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000
namespace Dogma.Forfeit.Law.File.Source.Tests
open Fine.Tests (x unknown sheet byLaw charge careful)
open Redress.Fault.Trials (harm day)
open Writing.Trials (sale loan office)
def display (a : Page) (v : Basis) (l : Option Redress.Loss := none) :=
  let b := claims a v l
  (b.1.map (fun t => (t.origin,t.tariff.fine)),b.2.map (fun z => (z.debtor,z.creditor,z.units)))
def contest := {charge 7 with papers:={(charge 7).papers with
  law:=some ⟨sale,.delay,⟨7,0,none⟩,.conflict⟩,proof:=.clash}}
def other := {byLaw with papers:={byLaw.papers with law:=some ⟨loan,.delay,⟨7,0,none⟩,.yes⟩}}
def quality := {byLaw with papers:={byLaw.papers with law:=some ⟨sale,.quality,⟨7,0,none⟩,.yes⟩}}
def forDefect :=
  let f := byLaw.incident.file
  {quality with incident:={quality.incident with late:=false,file:={f with breach:={f.breach with kind:=.defective}}}}
theorem simple :
    display byLaw .law=(some (.statute,7),none) ∧
    display byLaw .agreement=(none,none) ∧
    display contest .law=(some (.statute,7),none) ∧ Fine.unanimous contest=none ∧
    display other .law=(none,none) ∧ display quality .law=(none,none) ∧
    display forDefect .law=(some (.statute,7),none) ∧
    display {byLaw with asOf:=day 3} .law=(none,none) ∧
    display {byLaw with incident:=careful.incident} .law=(none,none) ∧
    display x .agreement=(some (.contract,5),none) ∧
    display unknown .agreement=(none,none) ∧
    display (sheet {office with debtor:=⟨2,false⟩}) .agreement=(none,none) ∧
    display (sheet {office with creditor:=⟨3,false⟩}) .agreement=(none,none) ∧
    display (sheet {office with subject:=[(loan,.delay)]}) .agreement=(none,none) ∧
    display (sheet {office with form:=.oral}) .agreement=(none,none) := by
  repeat' first | apply And.intro | rfl
def laterHarm := {harm with atTime:=day 5}
theorem extra :
    display byLaw .law (some laterHarm)=(some (.statute,7),some (2,3,90)) ∧
    display x .agreement (some laterHarm)=(some (.contract,5),some (2,3,90)) ∧
    display x .agreement (some {laterHarm with linked:=false})=(some (.contract,5),none) ∧
    display x .agreement (some {laterHarm with units:=0})=(some (.contract,5),none) ∧
    display (sheet {office with form:=.oral}) .agreement (some laterHarm)=(none,some (2,3,90)) ∧
    display careful .agreement (some laterHarm)=(none,none) := by
  repeat' first | apply And.intro | rfl

def dual (b : Bond) (flip := false) :=
  let xs := [(sale,Trigger.delay),(b,Trigger.delay)]
  sheet {office with subject:=if flip then xs.reverse else xs}
def twice := dual {sale with units:=2}
def different := dual {sale with debtor:=99}
def joined := {twice with papers:={twice.papers with law:=byLaw.papers.law}}
theorem descriptions :
    display twice .agreement=(none,none) ∧
    display (dual {sale with units:=2} true) .agreement=(none,none) ∧
    display different .agreement=(none,none) ∧
    display (dual {sale with debtor:=99} true) .agreement=(none,none) ∧
    display (dual {sale with object:=.thing 2}) .agreement=(none,none) ∧
    display (dual sale) .agreement=(some (.contract,5),none) ∧
    display (dual {sale with deal:=6,units:=2}) .agreement=(some (.contract,5),none) ∧
    display (dual {sale with key:=6,units:=2}) .agreement=(some (.contract,5),none) ∧
    display joined .law=(some (.statute,7),none) ∧
    display joined .agreement (some laterHarm)=(none,some (2,3,90)) ∧
    Fine.unanimous joined=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Law.File.Source.Tests
