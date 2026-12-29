import Dogma.CessionReceived
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Dogma.Cession.Turn.Tests
open Policy.Tests

def whole := {a with receipt:={a.receipt with what:={a.receipt.what with units:=80}}}
def payment : Item Delivery := ⟨80,17,⟨8,2⟩,⟨7,2,3,.money 1,20⟩⟩
def msg (pos : Nat) := Mail.Trials.letter (Policy.eventAt f whole 80).move 6 8 pos
def ordinary (pos : Nat) (law : Option Departure := none) (att := Evidence.unknown)
    (p := payment) (w := whole) :=
  (receipt f w ⟨9,3⟩ (Mail.Trials.inbox [msg pos]) p).map fun z =>
    let r := account z att law
    (r.received.event.what.recipient,r.received.balance,r.regime,r.forward)

theorem applications :
    ordinary 3 = some (3,60,.general,some 20) ∧
    ordinary 3 (some ⟨.warranty390,.act,true⟩) = ordinary 3 ∧
    ordinary 3 (some ⟨.collection389a,.code,true⟩) = some (3,60,.replacement .code,none) ∧
    ordinary 3 (some ⟨.collection389a,.nature,false⟩) = some (3,60,.omitted .nature,none) ∧
    ordinary 2 = none ∧
    ordinary 1 = some (3,80,.general,none) ∧
    ordinary 1 none .conflict = ordinary 1 ∧
    ordinary 1 none .no = some (3,80,.general,some 0) ∧
    ordinary 1 none .yes = some (3,80,.general,some 20) := by
  repeat' first | apply And.intro | rfl

theorem indirect :
    ordinary 3 none .yes {payment with time:=⟨4,1⟩}=none ∧
    ordinary 3 none .yes {payment with uid:=51}=none ∧
    ordinary 3 none .yes {payment with uid:=60}=none ∧
    ordinary 3 none .yes {payment with deal:=35}=none ∧
    ordinary 3 none .yes {payment with what:={payment.what with giver:=6}}=none ∧
    ordinary 3 none .yes {payment with what:={payment.what with recipient:=6}}=none ∧
    ordinary 3 none .yes payment a=none ∧
    ordinary 3 none .yes payment {whole with known:=⟨9,4⟩}=none ∧
    ordinary 3 none .yes payment {whole with event:=13}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Turn.Tests
