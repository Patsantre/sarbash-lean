import Dogma.NoticeBundleRun
set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 15500000
namespace Dogma.Repeat.Immediate.Bundle.Trial
open Pilot Check Positions.Tests
def one := {item 7 .yes with sent:=⟨⟨3,9⟩,.yes⟩}
def two := {item 3 .no with sent:=⟨⟨4,2⟩,.no⟩}
def also := {item 6 .no with sent:=⟨⟨4,1⟩,.no⟩}
def packet (ms : List Message) := given ms ⟨4,8⟩
def run (ms : List Message) (v := letter) (known : Option Bool := none) :=
  (inquiry (dossier known (some false)) request (packet ms) v).toOption.map fun r =>
    (r.1.sent,r.1.received,r.2.2.map fun z =>
      (z.facts.sent,z.facts.timelySend,z.facts.delivered,z.facts.timelyDelivery,
        z.rights.refund,z.rights.regress))

def other := {one with got:=some ⟨⟨4,7⟩,.no⟩}
def unclear := {two with got:=some ⟨⟨4,3⟩,.unknown⟩}

theorem paired :
    run [other,two]=some (.performed,.missed,[(true,true,true,false,true,true)]) ∧
    run [two,other]=run [other,two] ∧
    run [other,two] context=some (.performed,.missed,[(true,true,true,false,true,false)]) ∧
    run [other,two] ⟨.dispatch,.literal⟩=
      some (.performed,.missed,[(true,true,true,false,true,false)]) ∧
    run [other,two] letter (some false)=some (.performed,.missed,[]) ∧
    run [other,also] context=some (.performed,.missed,[(true,true,false,false,true,true)]) ∧
    run [other,unclear]=some (.performed,.unknown,
      [(true,true,true,false,true,true),(true,true,true,true,true,false)]) ∧
    run [other,{two with recipient:=1}]=none ∧
    run [other,{two with got:=some ⟨⟨4,4⟩,.yes⟩}]=none ∧
    run [other,other]=none := by
  repeat' first | apply And.intro | rfl

theorem records :
    channel request (packet [other,two])=.error .several ∧
    inquiry (dossier none (some false)) request
      {packet [other,two] with delivered:=⟨.yes,.unknown⟩} letter=.error .partialRecord ∧
    run []=some (.missed,.missed,[(false,false,false,false,true,true)]) ∧
    run [two]=some (.missed,.missed,[(true,false,true,false,true,true)]) ∧
    run [one,two]=some (.performed,.performed,[(true,true,true,false,true,true)]) := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.Immediate.Bundle.Trial
