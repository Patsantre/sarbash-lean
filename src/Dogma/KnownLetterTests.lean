import Dogma.KnownLetter
import Dogma.RiskBySubjectTests
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1500000
namespace Dogma.Cession.NoticeRisk.Subject.Known.Examples
open Tests

def job := {move with r:={move.r with b:={move.r.b with object:=.work 8}}}
def handed := {delivery with what:={delivery.what with object:=.work 8}}
def light := {fast with inventory:=.unknown}
def wrong := {msg 2 with addressed:=8}
def bad := {msg 2 with sent:=day 3}

theorem receipt :
    inspect job (day 3) light = none ∧ effect job light handed = none ∧
    removed job (day 3) light = true ∧ oldPay job light handed = true ∧
    removed job (day 3) {light with inventory:=.no} = true ∧
    removed job (day 3) {light with inventory:=.conflict} = false ∧
    removed job (day 3) {light with letters:=[msg 3]} = false ∧
    removed job (day 3) {light with letters:=[]} = false ∧
    removed job (day 3) {light with letters:=[wrong]} = false ∧
    removed job (day 3) {light with letters:=[msg 2,bad]} = false ∧
    removed job (day 3) {light with letters:=[msg 2,msg 3]} = true ∧
    oldPay job light {handed with what:={handed.what with recipient:=6}} = false ∧
    oldPay job light {handed with what:={handed.what with object:=.thing 8}} = false ∧
    oldPay job light {handed with uid:=mv.id} = false ∧
    oldPay job light {handed with time:=day 2} = false := by
  repeat' first | apply And.intro | rfl

theorem papers :
    inspect job (day 3) (post []) = some ⟨some 6,true,none⟩ ∧
    inspect job (day 3) {light with letters:=[]} = none ∧
    inspect job (day 3) fast = some ⟨none,true,some ⟨mv,.mayAsk,true⟩⟩ ∧
    inspect job (day 3) (add fast mv 3 (day 2)) = some ⟨none,false,some ⟨mv,.excluded,false⟩⟩ ∧
    oldPay job fast handed = oldPay job (add fast mv 3 (day 2)) handed := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.NoticeRisk.Subject.Known.Examples
