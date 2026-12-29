import Dogma.PriorExposure
import Dogma.BankSwitchTests
set_option autoImplicit false
namespace Dogma.Venue.Bank.Prior.Tests
open Checks
open Redress.ForcedUse.Bank (Letter)

def wire : Attempt := ⟨a,failure.record,1,77,some ⟨3,1⟩,some false,none⟩
def due := outlay moved nowAt bill (switchTo beside)
def defaulted : Item Freeze := ⟨62,17,⟨9,3⟩,⟨100,wire.transfer,77⟩⟩
def balance (n : Nat) : Balance := ⟨wire.transfer,1,nowAt,n⟩
def riskOf := endangered moved nowAt bill (switchTo beside) wire
def message (toAcct pos : Nat) : Item Letter :=
  ⟨63,17,⟨9,pos⟩,⟨7,20,10,200,toAcct,⟨8,4⟩⟩⟩
def told (l : Item Letter) :=
  outlay {moved with notified:=some l.time} nowAt bill (switchTo beside) {wire with message:=some l}

theorem received :
    due wire=some (20,10,10) ∧ due {wire with knewOld:=none}=none ∧
    due {wire with knowsChange:=none}=none ∧ due {wire with knowsChange:=some true}=none ∧
    due {wire with currency:=2}=none ∧
    due {wire with transfer:={wire.transfer with what:={wire.transfer.what with amount:=101}}}=none ∧
    told (message 220 0)=none ∧ told (message 220 1)=none ∧
    told (message 220 2)=some (20,10,10) ∧ told (message 210 2)=none ∧
    told {(message 220 2) with what:={(message 220 2).what with toParty:=11}}=none ∧
    outlay {moved with notified:=some ⟨9,0⟩} nowAt bill (switchTo beside) wire=none := by
  repeat' first | apply And.intro | rfl

theorem remainder :
    riskOf defaulted (balance 0)=some (20,100) ∧ riskOf defaulted (balance 30)=some (20,70) ∧
    riskOf defaulted (balance 100)=none ∧ riskOf defaulted (balance 101)=none ∧
    riskOf defaulted {(balance 0) with currency:=2}=none ∧
    riskOf defaulted {(balance 0) with atDate:=⟨9,9⟩}=none ∧
    riskOf {defaulted with time:=⟨9,0⟩} (balance 0)=none ∧
    riskOf {defaulted with what:={defaulted.what with bank:=200}} (balance 0)=none ∧
    riskOf {defaulted with what:={defaulted.what with payment:={wire.transfer with uid:=54}}}
      (balance 0)=none ∧
    endangered moved nowAt (extra 10 0) (switchTo beside) wire defaulted (balance 0)=some (20,100) ∧
    outlay moved nowAt (extra 10 0) (switchTo beside) wire=none := by decide

theorem twoRoutes :
    changed .quote moved nowAt=false ∧ cost .quote moved nowAt bill=none ∧ due wire=some (20,10,10) ∧
    outlay move nowAt bill papers wire=some (20,10,10) ∧ cost .quote move nowAt bill=some (20,10,10) ∧
    outlay {move with following:=via [{a with site:=34,clientAccount:=121}]} nowAt bill
      (switchTo {a with site:=34,clientAccount:=121}) wire=none ∧
    outlay {moved with following:=via [beside,a]} nowAt bill (switchTo beside) wire=none := by decide
end Dogma.Venue.Bank.Prior.Tests
