import Dogma.GuaranteeCopies
import Dogma.GuaranteeRelianceTests
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace Dogma.Guarantee.Call.Bundle.Trial
def send (p : Rule) := Reliance.Trial.make {Reliance.Trial.sent with filing:=p}
def two : Rule := {required:=[⟨7,none⟩,⟨7,some [.original]⟩]}
def k := {act with form:=.copy}
def pack (as : List Annexure) := {file with main:={sheet with annexes:=as}}
def yes := some (true,true,true)
def no := some (false,false,false)
def submit (p f) := report (send p) f 100

theorem matchings :
    submit two (pack [act])=some (true,false,true) ∧
    submit two (pack [act,k])=yes ∧ submit two (pack [k,act])=yes ∧
    submit two (pack [k,k])=no ∧ submit two (pack [act,act])=yes ∧
    submit prescribed (pack [k])=no ∧ submit prescribed amended=yes ∧
    submit prescribed file=no ∧ submit {} file=yes ∧
    submit prescribed {file with main:={sheet with inventoryKnown:=false}}=none ∧
    submit prescribed (pack [{act with conforms:=none}])=none := by
  repeat' first | apply And.intro | rfl

theorem form :
    submit {} {file with form:=.oral}=some (false,false,true) ∧
    submit {} {file with form:=.authenticatedElectronic}=yes ∧
    submit {} {file with bodyStates:=[]}=no ∧
    submit {} {file with main:={sheet with fromParty:=4}}=no ∧
    submit {} {file with main:={sheet with toParty:=2}}=no ∧
    submit {} {file with main:={sheet with guarantee:=6}}=no ∧
    submit {} {file with ground:=15,bodyStates:=[15]}=no ∧
    submit {} {file with main:={sheet with delivery:=.notDelivered}}=none ∧
    report {send two with signed:=(send prescribed).signed} amended 100=none ∧
    submit {} {file with requested:=101}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Call.Bundle.Trial
