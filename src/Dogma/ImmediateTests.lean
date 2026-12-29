import Dogma.LiveTrials
import Dogma.ImmediateWorld
set_option autoImplicit false
set_option maxHeartbeats 10500000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated
set_option maxRecDepth 24000
namespace Check
open Pilot Positions.Tests
def proof : Scope := ⟨.yes,.yes⟩
def request : Link := ⟨3,4,.yes,false⟩
def item (pos : Nat) (grade : Dogma.Evidence) : Message :=
  ⟨3,7,2,4,⟨⟨4,2⟩,.yes⟩,some ⟨⟨4,pos⟩,grade⟩⟩
def given (xs : List Message) (cut := Moment.mk 4 5) : Packet := ⟨cut,proof,proof,xs⟩
def lookup (s : Packet) (r : Reading) :=
  (combine (shifted 1) request s r).toOption.map fun y =>
    (y.1.sent,y.1.received,y.2.possible.map Rights.regress)
def field (pos : Nat) (grade : Dogma.Evidence) (r := letter) :=
  lookup (given [item pos grade]) r
def rate (s : Packet) := (docket (shifted 1) 3 s).toOption.map fun d => (d.sent,d.received)
def sameTime := {item 5 .yes with got:=some ⟨⟨4,2⟩,.yes⟩}
def weekend := {item 5 .no with sent:=⟨⟨4,3⟩,.no⟩}
def early := {given [] with sent:=⟨.no,.yes⟩,delivered:=⟨.no,.yes⟩}
def partialFile := {given [] with sent:=⟨.yes,.no⟩,delivered:=⟨.yes,.unknown⟩}
def beforeAnother :=
  let i := Tests.Live.form 1 [Tests.Live.contract 1,⟨3,17,1,3,.paid 2 1 2 1⟩]
  (docket i 3 {early with asOf:=⟨1,4⟩}).toOption.map fun y => (y.sent,y.received)

theorem laterThanOutlay :
    field 5 .yes=some (.performed,.performed,[true]) ∧
    field 5 .no=some (.performed,.missed,[true]) ∧
    field 5 .unknown=some (.performed,.unknown,[true]) ∧
    field 5 .conflict=some (.performed,.conflict,[true]) ∧
    field 5 .yes context=some (.performed,.performed,[true]) ∧
    field 5 .yes ⟨.dispatch,.literal⟩=some (.performed,.performed,[false]) ∧
    field 3 .yes=some (.performed,.performed,[false]) ∧
    field 3 .no=some (.performed,.missed,[true]) ∧
    field 3 .no context=some (.performed,.missed,[false]) ∧
    field 4 .yes=none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cutAndRecord :
    beforeAnother=some (.pending,.pending) ∧
    rate early=some (.pending,.pending) ∧
    rate (given [])=some (.missed,.missed) ∧
    rate partialFile=some (.unknown,.unknown) ∧
    channel request partialFile=.error .partialRecord ∧
    rate (given [item 3 .yes,weekend])=some (.performed,.performed) ∧
    channel request (given [item 3 .yes,weekend])=.error .several ∧
    rate (given [item 5 .yes,item 5 .no])=none ∧
    rate (given [sameTime])=none ∧
    lookup (given [item 5 .conflict] ⟨4,4⟩) letter=some (.performed,.missed,[true]) ∧
    rate (given [item 5 .yes] ⟨4,3⟩)=none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem aboutThisPayment :
    rate (given [{item 5 .yes with sender:=1}])=none ∧
    rate (given [{item 5 .yes with recipient:=1}])=none ∧
    rate (given [{item 5 .yes with payment:=4}])=none ∧
    rate (given [{item 5 .yes with debt:=8}])=none ∧
    rate (given [{item 5 .yes with sent:=⟨⟨4,1⟩,.yes⟩}])=none ∧
    rate (given [{item 5 .yes with sent:=⟨⟨4,6⟩,.yes⟩}])=none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end Check
end Dogma.Repeat.Immediate
