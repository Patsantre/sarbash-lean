import Dogma.ShipmentLoss
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Redress.Cooperate.Shipment.Cost.Tests
open Shipment.Tests (survey reserve arrival)

def issue : Receiver.Matter := ⟨4,survey.b,0,⟨9,3⟩⟩
def owner (f : Fault.Finding) : Receiver.Statement :=
  ⟨issue,20,.fault,⟨⟨⟨10,0⟩,.yes⟩,f⟩,none⟩
def file (f : Fault.Finding := ⟨⟨10,1⟩,.unknown⟩) : Receiver.File :=
  ⟨issue,owner f,[],some ⟨9,4⟩,some ⟨11,1⟩⟩
def cost : Loss := ⟨77,2,7,10,20,⟨9,4⟩,true,1,40⟩
def ask (x := survey) (d := file ⟨⟨10,1⟩,.unknown⟩) (t : Moment := ⟨11,1⟩) (l := cost) :=
  (check x d t l).map fun (p,g,b) =>
    (p,g,b.map fun (z : Bond) => (z.key,z.debtor,z.creditor,z.units,z.source))
def claimed := some (20,Evidence.yes,some (77,20,10,40,7))
def unearned := some (20,Evidence.yes,(none : Option (Nat × Nat × Nat × Nat × Nat)))

theorem shipment :
    ask survey=claimed ∧
    ask (reserve 99 100)=none ∧ ask (reserve 100 99)=none ∧
    ask {survey with alternative:=some 16}=none ∧
    ask {survey with letters:=[arrival]}=none ∧
    ask {survey with letters:=[{arrival with time:=⟨9,4⟩}]}=claimed ∧
    ask {survey with letters:=[{arrival with uid:=4,what:={arrival.what with buyer:=21}}]}=none ∧
    ask {survey with stock:={survey.stock with uid:=6}}=none ∧
    ask {survey with completeThrough:=some ⟨9,2⟩}=none := by
  repeat' first | apply And.intro | rfl

theorem response :
    ask (t:=⟨11,0⟩)=some (20,.unknown,none) ∧
    ask (d:=file ⟨⟨11,1⟩,.yes⟩)=some (20,.no,none) ∧
    ask (d:=file ⟨⟨11,2⟩,.yes⟩) (t:=⟨12,0⟩)=claimed ∧
    ask (l:={cost with victim:=20})=unearned ∧
    ask (l:={cost with linked:=false})=unearned ∧
    ask (l:={cost with obligation:=9})=unearned ∧
    ask (l:={cost with atTime:=⟨9,2⟩})=unearned ∧
    ask (l:={cost with id:=7})=unearned ∧
    ask (l:={cost with units:=0})=unearned := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Cooperate.Shipment.Cost.Tests
