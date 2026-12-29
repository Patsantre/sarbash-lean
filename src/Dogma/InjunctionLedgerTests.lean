import Dogma.InjunctionLedger
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 24000
namespace Dogma.Injury.Restraint.Decision.Incident.Tests
open Dogma.Redress.Fault.Trials (day)
def dutyInfo : Bond := ⟨60,33,14,.agreement,18,28,.abstain,.information 12,1⟩
def disclosure : Case :=
  ⟨dutyInfo,day 1,day 10,.yes,⟨28,18,.abstain,.information 12,1⟩,day 4,day 5⟩
def publication : Signal :=
  ⟨62,dutyInfo,dutyInfo.answer,day 2,day 7,day 3,.yes,true,.unknown⟩
def harm : Redress.Loss := ⟨71,33,60,28,18,day 3,true,1,9⟩
def remittance : Item Delivery := ⟨72,33,⟨3,2⟩,⟨71,18,28,.money 1,9⟩⟩
def violation : Redress.Incident := ⟨dutyInfo,day 2,.forbidden⟩

def alternate := {publication with key:=63,first:=day 3}
def charge : Sheet := ⟨publication,harm,day 3,.yes⟩
def reassigned := {charge with signal:=alternate}
def history : Book := ⟨publication,[publication,alternate],[charge],[]⟩
def hearing (b : Book) (a := charge) (x := disclosure) (p := Evidence.yes) :=
  combined b .continuing x p a
def order := some (model disclosure)
def open9 := some (Account.mk 0 9 0)
def pay (n : Nat) := {remittance with what:={remittance.what with units:=n}}

theorem protection :
    Redress.demand (act charge) disclosure.filed harm true []=some 9 ∧
    Redress.demand (act reassigned) disclosure.filed harm true []=some 9 ∧
    hearing history=(order,open9) ∧
    hearing history reassigned=(order,none) ∧
    hearing {history with current:=alternate}=(order,open9) ∧
    hearing {history with papers:=[charge,reassigned]}=(order,none) ∧
    hearing {history with papers:=[reassigned]} reassigned=(order,open9) ∧
    hearing {history with acts:=[publication,{alternate with key:=62}]}=(none,none) ∧
    hearing history charge {disclosure with compatible:=.no}=(none,open9) ∧
    hearing history charge disclosure .unknown=(none,open9) := by
  repeat' first | apply And.intro | rfl

theorem payments :
    hearing {history with paid:=[pay 8]}=(order,some ⟨8,1,0⟩) ∧
    hearing {history with paid:=[pay 9]}=(order,some ⟨9,0,0⟩) ∧
    hearing {history with paid:=[pay 10]}=(order,some ⟨9,0,1⟩) ∧
    hearing {history with paid:=[{pay 9 with time:=day 2}]}=(order,open9) ∧
    hearing {history with paid:=[{pay 9 with time:=⟨4,1⟩}]}=(order,open9) ∧
    hearing {history with paid:=[{pay 9 with what:={remittance.what with recipient:=29}}]}=(order,open9) ∧
    hearing {history with paid:=[pay 8,{pay 1 with time:=⟨3,3⟩}]}=(order,none) ∧
    hearing {history with paid:=[pay 8,{pay 1 with time:=⟨3,3⟩,uid:=73}]}=(order,some ⟨9,0,0⟩) := by
  repeat' first | apply And.intro | rfl

def ended := {publication with untilAt:=day 3}
def threat := {alternate with occurred:=false,risk:=.yes}
def prior := {charge with signal:=ended}
def future := {charge with signal:=threat}
def linked : Book := ⟨threat,[ended,threat],[prior],[]⟩

theorem forward :
    hearing linked prior=(order,open9) ∧
    hearing {linked with current:=ended} prior=(none,open9) ∧
    hearing {linked with papers:=[future]} future=(order,none) ∧
    hearing {linked with current:={threat with key:=64}} prior=(none,open9) ∧
    hearing {linked with paid:=[pay 9]} prior=(order,some ⟨9,0,0⟩) := by
  repeat' first | apply And.intro | rfl

end Dogma.Injury.Restraint.Decision.Incident.Tests
