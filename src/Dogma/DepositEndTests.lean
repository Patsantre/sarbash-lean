import Dogma.DepositEndLedger
import Dogma.RefusedClearTests
set_option autoImplicit false
set_option maxHeartbeats 5300000
namespace Dogma.Deposit.Price.Ending.Tests
open Dogma.Deposit.Trials Price.Tests

def stated := endAt ⟨6,3⟩
def confirm := act money 14 6 3 .clear
def appeared := [here money]
def pay := disburse money .seller
def full := [here money,pay]
def atEnd := act money 15 8 4 (.paid .seller money.debt.object money.debt.units)

theorem withoutCopy :
    possible stated d [] ⟨7,2⟩ .seller=false ∧
    can stated d [] ⟨6,2⟩ .seller=some false ∧
    can stated d [] ⟨6,3⟩ .seller=some true ∧
    can stated d [confirm] ⟨6,3⟩ .seller=some true ∧
    can stated d appeared ⟨8,2⟩ .seller=some true ∧
    can stated d bySeller ⟨7,1⟩ .seller=none ∧
    can r d [] ⟨8,2⟩ .seller=some false ∧
    can r d bySeller ⟨7,1⟩ .seller=some true ∧
    can stated d full ⟨8,3⟩ .seller=none ∧
    audit stated d full ⟨8,2⟩=some .held ∧
    audit stated d full ⟨8,3⟩=some (.out .seller) ∧
    audit stated d [confirm,here money,pay] ⟨8,3⟩=some (.out .seller) ∧
    audit r d bySeller ⟨8,3⟩=some (.out .seller) ∧
    audit stated d byBuyer ⟨8,3⟩=some (.out .buyer) := by
  repeat' first | apply And.intro | rfl

theorem controls :
    audit stated d [pay] ⟨8,3⟩=none ∧
    audit (endAt ⟨8,3⟩) d full ⟨8,3⟩=none ∧
    audit (endAt ⟨8,2⟩) d full ⟨8,3⟩=some (.out .seller) ∧
    audit stated d [here money,pay,atEnd] ⟨8,4⟩=none ∧
    audit stated d [here money,pay,atEnd] ⟨8,3⟩=some (.out .seller) ∧
    audit stated d [{here money with what:={ (here money).what with account:=4}},pay] ⟨8,3⟩=none ∧
    audit stated d [here money,{pay with what:={pay.what with towards:=70}}] ⟨8,3⟩=none ∧
    audit stated d [here money,{pay with what:={pay.what with move:=.paid .seller money.debt.object 99}}]
      ⟨8,3⟩=none ∧
    audit late d full ⟨8,3⟩=none ∧
    audit early d bySeller ⟨7,0⟩=some .held ∧
    audit early d bySeller ⟨7,1⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Price.Ending.Tests
