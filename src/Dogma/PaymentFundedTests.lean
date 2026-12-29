import Dogma.PaymentBothSides
import Dogma.PaymentMoneyTests
set_option autoImplicit false
set_option maxRecDepth 18000
namespace Dogma.Reserve.PaymentBargain.Money.Funded.Tests
open Money.Trial (a ask blank openUse next)
def ended (u : Moment) :=
  ask {a with file:={a.file with funding:={a.file.funding with time:=u}},discharge:=some ⟨3,0⟩}
def atEnd := ended ⟨3,0⟩
def late := ended ⟨3,1⟩
theorem timeOfCash :
    Money.zero late next=some 0 ∧
    zero late next=none ∧ title late next=none ∧
    title {late with contract:=.includeFee} next=none ∧
    zero atEnd next=some 0 ∧ title atEnd next=some .exceptDeposit ∧
    zero atEnd ⟨2,9⟩=none ∧ zero openUse next=some 0 ∧
    Money.report openUse [] next blank=none ∧
    zero {atEnd with contract:=.includeFee} next=none ∧
    title {atEnd with contract:=.includeFee} next=some .specialContract ∧
    zero {atEnd with contract:=.unknown} next=none := by
  repeat' first | apply And.intro | rfl

def table (expense gain : Nat) : Both :=
  ⟨⟨some ⟨100,82⟩,true,some ⟨0,none⟩,some expense,true⟩,some gain,some 0⟩
theorem costs :
    figures (table 18 9) 0=some (0,-9) ∧ figures (table 18 27) 0=some (0,9) ∧
    smallest (table 18 9)=none ∧ smallest (table 18 27)=some 0 ∧
    figures (table 21 21) 0=some (-3,3) ∧ figures (table 21 21) 3=some (0,0) ∧
    smallest (table 21 21)=some 3 ∧ smallest (table 21 20)=none ∧
    figures {table 21 21 with proceeds:=none} 0=none ∧
    zero atEnd next=some 0 ∧
    (Money.report atEnd [] next (table 21 21).giver).bind Report.afterUseFee=some (-3) := by
  repeat' first | apply And.intro | rfl

theorem specific (n : Nat) : Fair (table 21 21) n ↔ n=3 := by
  have z : figures (table 21 21) 0=some (-3,3) := rfl
  rw [range z]
  change 3 ≤ n ∧ (n : Int)≤3 ↔ _
  omega
end Dogma.Reserve.PaymentBargain.Money.Funded.Tests
