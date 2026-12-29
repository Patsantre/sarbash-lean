import Dogma.PluralIdealTests
import Dogma.PluralBoundTests
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 23000
namespace Dogma.Plural.External.Tests
open Active Trials Inside

def receivedTwice (k := 20) (pos := 5) :=
  hist (sides 2) [wire 2 20 1 10 5,wire 3 k 2 10 7 11] [letter 10 (some pos) .yes 1 21]

theorem sameBeneficiary :
    account (receivedTwice 20) 10 20=none ∧
    outsideBalance (receivedTwice 20) 10 20=some 0 ∧
    basis (request (receivedTwice 20) 20)=some 2 ∧
    basis (request (receivedTwice 20) 21)=some 0 ∧
    part (request (receivedTwice 20) 20) 21=some ⟨2,2⟩ ∧
    reimburse (request (receivedTwice 20) 20) 21=some ⟨2,2⟩ ∧
    reimburse (request (receivedTwice 20) 20) 20=none ∧
    reimburse (request (receivedTwice 20) 20 11) 21=some ⟨2,2⟩ ∧
    ([4,5,6].map fun i => reimburse (request (receivedTwice 20 i) 20) 21)=
       [some ⟨2,2⟩,some ⟨2,2⟩,some ⟨2,2⟩] ∧
    ([4,5,6].map fun i => reimburse (request (receivedTwice 21 i) 21) 20)=
       [some ⟨2,2⟩,none,some ⟨1,2⟩] ∧
    ([4,5,6].map fun i => reimburse (request (receivedTwice 21 i) 20) 21)=
       [none,none,some ⟨1,2⟩] ∧
    outsideBalance (receivedTwice 21) 11 21=some 0 ∧
    reimburse (request {receivedTwice 20 with complete:=.unknown} 20) 21=none := by decide

def stillOne (k : Person) :=
  request (hist oneThing [wire 2 20 1 10 5 10 (.thing 2),wire 3 k 1 10 7 11 (.thing 2)]
    [letter 10 (some 5) .yes 1 21]) 20

theorem idealTransfer :
    Ideal.reimburse given 21=some ⟨1,2⟩ ∧ Ideal.reimburse given 20=none ∧
    Ideal.reimburse given 22=none ∧ Ideal.reimburse sameTwice 21=some ⟨1,2⟩ ∧
    Ideal.reimburse {given with agreement:=.written [(21,1),(20,0)]} 21=some ⟨1,1⟩ ∧
    Ideal.reimburse receivedGoods 20=none ∧ reimburse given 21=none ∧
    Ideal.reimburse (stillOne 20) 21=some ⟨1,2⟩ ∧
    Ideal.reimburse (stillOne 21) 21=none := by decide

end Dogma.Plural.External.Tests
