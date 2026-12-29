import Dogma.ReplaceJoined
import Dogma.ReplaceOtherTests
import Dogma.ReplaceUnitsTests
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
namespace Dogma.Injury.Replace.Other.Together.Tests
open Replace.Trials (r far newPrice)
open Replace.Units.Tests (four first second)
open Replace.Other.Tests (file pay)
def original := {file with contract:=four,incident:={file.incident with debt:=four.duty}}
def delivery : Units.Charges := ⟨.shipment,.shipment⟩
def check (xs : Deliveries) (ps : Deliveries) (v := delivery) (f := original) :=
  (review v {f with paid:=ps} xs r [newPrice 12 9] (some {far with freight:=3,other:=1})).map
    fun w => (w.2.1,w.2.2.difference.openAmount,w.2.2.more.openAmount,w.2.2.difference.extra)
def money := pay 51 31 7
def later := pay 52 43 1

theorem complete :
    check [] []=[(8,8,2,0)] ∧ check [first] []=[(7,7,2,0)] ∧
    check [first,second] [money]=[(7,0,2,0)] ∧
    check [first] [money,later]=[(7,0,1,0)] ∧
    check [first] [pay 51 31 8]=[(7,0,2,1)] ∧
    check [first] [money,later] ⟨.unitPrice,.unitPrice⟩=[(15,8,1,0)] ∧
    check [first] [money,later] ⟨.shipment,.unitPrice⟩=[(9,2,1,0)] ∧
    check [first] [money,later] ⟨.unitPrice,.shipment⟩=[(13,6,1,0)] := by
  repeat' first | apply And.intro | rfl
theorem guards :
    check [first] [pay 11 31 7]=[] ∧
    check [first,first] [money]=[] ∧ check [first] [money,money]=[] ∧
    check [first] [] delivery {original with incident:=file.incident}=[] ∧
    check [first] [] delivery {original with classified:=.freight}=[] ∧
    check [first] [] delivery {original with counted:=[81]}=[] ∧
    check [first] [] delivery {original with loss:={file.loss with linked:=false}}=[] ∧
    check [first] [pay 51 43 2]=[(7,7,0,0)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Replace.Other.Together.Tests
