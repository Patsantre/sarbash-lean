import Dogma.BankClaimFact
import Dogma.TriggerFaultTests
import Dogma.GuaranteeDeskForm
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 5600000
namespace Dogma.Guarantee.Desk.Clock.Example
open Pause.Scrutiny.Trial (home)
open Call.Trigger.Fault.Check (cover fixedLater insured proper)
open Desk.Trial (book annex)
def asked (p : Call.Rule) :=
  book {home with copy:=Pause.Maturity.Trial.sent p 20}
def onSend := asked {Call.prescribed with deadline:=.dispatch}
def onDelivery := asked {Call.prescribed with deadline:=.receipt}
def third (b : Bool) := book {onSend.file with request:={Call.amended with
    main:={Call.amended.main with channel:=.courier 4,dispatchCounts:=b}}}
def uncured := cover [.uncured]
theorem repair :
    clean onSend=true ∧ clean onDelivery=true ∧
    arrival onSend=some ⟨9,1⟩ ∧ arrival onDelivery=some ⟨11,1⟩ ∧
    factAt onSend fixedLater .uncured=some .yes ∧
    factAt onDelivery fixedLater .uncured=some .no ∧
    together onSend uncured fixedLater=some [.uncured] ∧
    together onDelivery uncured fixedLater=some [] ∧
    together onDelivery (cover [.defectByDue]) fixedLater=some [.defectByDue] := by
  repeat' first | apply And.intro | rfl
theorem channel :
    arrival (third false)=none ∧ pending (third false)=[.late] ∧
    together (third false) uncured fixedLater=none ∧
    together (third true) uncured fixedLater=some [.uncured] ∧
    defects (third false)=[] ∧
    together (annex [14]) uncured fixedLater=some [] ∧
    arrival (annex [14])=some ⟨13,2⟩ ∧
    arrival (annex [])=some ⟨13,2⟩ ∧
    verified (annex []) insured proper=some [.risk 33] ∧
    together (annex []) insured proper=some [] ∧
    together (annex [14]) insured proper=some [.risk 33] := by
  repeat' first | apply And.intro | rfl
def earlier := {onDelivery with cut:=⟨11,0⟩}
theorem snapshot :
    arrival earlier=none ∧ together earlier uncured fixedLater=none ∧
    arrival {earlier with cut:=⟨11,1⟩}=some ⟨11,1⟩ ∧
    clean (annex [14])=true ∧
    arrival {annex [14] with cut:=⟨14,0⟩}=none ∧
    arrival {annex [14] with cut:=⟨14,1⟩}=some ⟨13,2⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Desk.Clock.Example
