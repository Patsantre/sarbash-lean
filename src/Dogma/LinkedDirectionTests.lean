import Dogma.LinkedDirection
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.Quantity.Tests
open Linked.Tests

def missing := withTape (buy 100) cash
def money := remit 55 6 3 19
def mistaken : Quality.Event := ⟨money,1,true⟩
def purchase (x : Item Delivery) := withTape missing (cash++[x])
def nextOffer : Quality.Event :=
  let e := atSix 100 false
  {e with act:={e.act with time:=⟨6,4⟩}}

def ask (f : Contract) (e : Quality.Event) (a : Timing.Fixed.Reply) :=
  assess f e DefaultTime.base.places a .with328 .explanation .cooperation .decline 55 harm
def compare (f : Contract) (e : Quality.Event) (a : Timing.Fixed.Reply) :=
  compareAt .reasonable f e DefaultTime.base.places a .with328 .cooperation .stop 55 harm

theorem invalid :
    ask missing mistaken .received=none ∧ compare missing mistaken .received=none ∧
    ask sale mistaken .received=none ∧ compare sale mistaken .received=none ∧
    ask sale {mistaken with received:=false} .waiting=none ∧
    ask sale {nextOffer with act:={nextOffer.act with deal:=18}} .waiting=none ∧
    ask sale {nextOffer with act:={nextOffer.act with what:={nextOffer.act.what with giver:=21}}}
      .waiting=none ∧
    ask sale {nextOffer with act:={nextOffer.act with what:={nextOffer.act.what with object:=.thing 9}}}
      .waiting=none := by
  repeat' first | apply And.intro | rfl

open Exchange.Batch
theorem proper :
    scheduled (purchase money) ⟨6,2⟩=some none ∧
    scheduled (purchase money) ⟨6,3⟩=some (some ⟨7,11⟩) ∧
    ask (purchase money) nextOffer .waiting=some ⟨some ⟨7,11⟩,none,false,true⟩ ∧
    compare (purchase money) nextOffer .waiting=ask (purchase money) nextOffer .waiting ∧
    ask (purchase {money with deal:=18}) nextOffer .waiting=some ⟨none,none,true,true⟩ ∧
    totals contract (accepted (purchase money) nextOffer) ⟨6,4⟩=some ⟨0,100⟩ ∧
    totals contract (accepted (purchase money) {nextOffer with received:=true}) ⟨6,4⟩=some ⟨100,100⟩ ∧
    compare (purchase money) {nextOffer with received:=true} .received=
      some ⟨some ⟨7,11⟩,none,false,true⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.ExchangeTime.Linked.Quantity.Tests
