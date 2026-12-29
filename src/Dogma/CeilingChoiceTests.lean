import Dogma.CeilingChoice
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Redress.Cap.Intent.Tests
open Cap.Trials (entry b t injury record restriction breachAt)
open Fault.Trials (day missing)
def before : Clause := {b with adhesion:=false,intent:=true}
def afterCase : Clause := {before with signed:=⟨4,3⟩}
def test (g : Option Fault.Degree) (c := before) : File :=
  ⟨{breachAt .yes with grade:=g.map fun k => (day 5,k)},missing,t,injury,entry,restriction,c,record⟩
def known := test (some .deliberate)
def simple := test (some .simple)
def askNow (x : File) (r := Reach.author) (v := Severance.part) (z := Unproved.proofRisk) :=
  views x r v z

theorem acts :
    askNow known=[⟨.intent,true,false,true,80⟩] ∧
    askNow simple=[⟨.absence,false,false,true,30⟩] ∧
    askNow simple .author .whole=[⟨.absence,false,false,true,80⟩] ∧
    askNow {known with terms:={before with intent:=false}}=[⟨.intent,true,false,false,80⟩] ∧
    askNow {simple with terms:={before with intent:=false}}=[⟨.absence,false,false,false,30⟩] ∧
    askNow {simple with terms:={before with adhesion:=true}}=[⟨.absence,false,true,true,80⟩] ∧
    askNow {simple with terms:={before with adhesion:=true}} .common=[⟨.absence,false,false,true,30⟩] ∧
    askNow {simple with terms:={before with consumer:=true}} .common=[⟨.absence,false,true,true,80⟩] ∧
    askNow {known with terms:={before with adhesion:=true}}=[⟨.intent,true,true,true,80⟩] := by
  repeat' first | apply And.intro | rfl

theorem time :
    askNow {known with terms:=afterCase}=[⟨.intent,true,false,false,30⟩] ∧
    askNow {known with terms:={afterCase with intent:=false}}=[⟨.intent,true,false,false,80⟩] ∧
    askNow {known with terms:={afterCase with cap:=0}}=[⟨.intent,true,false,false,0⟩] ∧
    askNow {known with terms:={afterCase with signed:=⟨4,2⟩}}=[] ∧
    askNow {known with terms:={afterCase with byParty:=5}}=[] ∧
    askNow {known with terms:={afterCase with signed:=⟨6,1⟩}}=[] ∧
    askNow {known with loss:={injury with units:=90}}=[] ∧
    askNow {known with finding:=⟨day 5,.no⟩}=[] := by
  repeat' first | apply And.intro | rfl

def untimed := test none
def pending := {untimed with cut:=⟨5,1⟩}
theorem recordMatters :
    blame pending=some .unsettled ∧ askNow pending=[] ∧
    askNow untimed=[⟨.burden,true,false,true,80⟩] ∧
    askNow untimed .author .part .leaveOpen=[⟨.burden,false,false,true,30⟩,⟨.burden,true,false,true,80⟩] ∧
    askNow {untimed with finding:=⟨day 5,.no⟩}=[⟨.absence,false,false,true,30⟩] ∧
    askNow {untimed with finding:=⟨day 5,.yes⟩}=[⟨.intent,true,false,true,80⟩] ∧
    askNow {untimed with finding:=⟨day 7,.yes⟩}=[⟨.burden,true,false,true,80⟩] ∧
    askNow {untimed with finding:=⟨day 4,.yes⟩}=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Cap.Intent.Tests
