import Dogma.RubleMeaning
import Dogma.CurrencyReceiptTrials
set_option autoImplicit false
namespace Dogma.Currency.Text.Tests
open Receipt

def ruble := base .domestic 100 9
def indexed : Dossier := .explicit {measure:=.reference x,payable:=.rubles,instrument:=.currency}
def real : Dossier := .explicit {measure:=.reference x,payable:=.fx 0,instrument:=.currency}
def tender (c : Case) (d : Dossier) (n k : Nat) :=
  collect .fields price d c ⟨entry k n 9,.currency⟩ directScope

theorem clauses :
    expression ruble.clause=(true,true) ∧ expression Currency.nominal.clause=(false,true) ∧
    expression native.clause=(false,false) ∧
    tender ruble .ordinary 30 1=some (settle 100 30) ∧ tender ruble .unknown 30 1=none ∧
    tender ruble .ordinary 30 2=none ∧
    tender {ruble with debtor:=10} .ordinary 30 1=none ∧
    tender Currency.nominal indexed 90 1=some (settle 90 90) ∧
    tender Currency.nominal .ordinary 90 1=none ∧
    tender Currency.nominal indexed 10 2=none ∧
    tender native real 10 2=some (settle 10 10) ∧
    tender native real 90 1=none ∧
    collect .fields price real native paidByDoc docScope=none ∧
    domain (.explicit {measure:=.reference x,payable:=.fx 1,instrument:=.currency})=none ∧
    domain (.explicit {measure:=.reference (.account 0),payable:=.fx 0,instrument:=.currency})=none := by
  repeat' first | apply And.intro | rfl

theorem examples :
    exampleOf (.gift 10 20 .spouses)=some .spousesOrCloseKin ∧
    exampleOf (.gift 10 20 .close)=some .spousesOrCloseKin ∧
    exampleOf (.gift 10 20 .other)=none ∧ exampleOf (.gift 10 10 .close)=none ∧
    exampleOf (.account 20 10 true)=some .bankAccount ∧
    exampleOf (.account 20 10 false)=none ∧
    exampleOf (.purchase 20 10 true)=some .purchaseAtBank ∧
    exampleOf (.purchase 20 10 false)=none ∧
    exampleOf (.store 20 10 true)=some .dutyFree ∧
    exampleOf (.store 20 10 false)=none ∧
    store (.account 20 10 true) native directScope paid=none ∧
    store (.store 20 10 true) native directScope paid=some (settle 10 10) ∧
    store (.store 20 11 true) native directScope paid=none ∧
    store (.store 20 10 true) native docScope paid=none ∧
    store (.store 20 10 true) native
      {directScope with finding:={native.permit with event:=32}} paid=none ∧
    store (.store 20 10 true) native
      {directScope with finding:={native.permit with conditions:=.unknown}} paid=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Currency.Text.Tests
