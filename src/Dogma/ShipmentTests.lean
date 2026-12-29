import Dogma.Shipment
set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Shipment.Tests
def survey : Inquiry :=
  ⟨{DemandTime.b with object:=.thing 81},81,⟨1,0⟩,⟨8,9⟩,.terms,[15,16],none,
    ⟨4,2,⟨9,3⟩,⟨10,7,81,100,100⟩⟩,[],some ⟨9,3⟩⟩
def arrival : Item Direction := ⟨31,2,⟨9,3⟩,⟨20,10,7,15⟩⟩
def test (e : Item Direction) := assess {survey with letters:=[e]}
def reserve (n m : Nat) :=
  {survey with stock:={survey.stock with what:={survey.stock.what with packed:=n,vehicle:=m}}}
def two (x : Inquiry) := (possible x false,possible x true,assess x)

theorem cargo :
    two survey=(false,true,some true) ∧
    two (reserve 99 100)=(false,false,some false) ∧
    two (reserve 101 99)=(false,false,some false) ∧
    two {survey with alternative:=some 16}=(true,true,some false) ∧
    two {survey with letters:=[arrival]}=(true,true,some false) ∧
    assess {survey with alternative:=some 55}=none ∧
    assess {survey with stock:={survey.stock with what:={survey.stock.what with goods:=88}}}=none ∧
    assess {survey with completeThrough:=some ⟨9,2⟩}=none ∧
    assess {survey with completeThrough:=none}=none ∧
    assess {survey with limit:=⟨9,3⟩}=none ∧
    assess {survey with source:=.act}=some false ∧
    assess {survey with source:=.law}=some true ∧
    assess {survey with source:=.habit}=some true ∧
    assess {survey with source:=.nature}=some true := by
  repeat' first | apply And.intro | rfl

theorem register :
    test arrival=some false ∧ test {arrival with time:=⟨9,4⟩}=some true ∧
    test {arrival with time:=⟨0,2⟩}=some true ∧ test {arrival with deal:=1}=some true ∧
    test {arrival with what:={arrival.what with forDebt:=90}}=some true ∧
    test {arrival with what:={arrival.what with supplier:=18}}=some true ∧
    test {arrival with what:={arrival.what with buyer:=11}}=some true ∧
    test {arrival with what:={arrival.what with address:=22}}=some true ∧
    assess {survey with letters:=[arrival,arrival]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Cooperate.Shipment.Tests
