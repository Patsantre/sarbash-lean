import Dogma.PluralIdeal
import Dogma.PluralReceiptTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000
namespace Dogma.Plural.External.Tests
open Inside Active Trials

def oneThing := sides 1 true true 1 (.thing 2) true
def intact := wire 1 20 1 10 2 11 (.thing 2)
def given := request (hist oneThing [intact]) 20
def earlierThing := wire 2 21 1 10 3 10 (.thing 2)
def sameTwice := request (hist oneThing [intact,earlierThing]) 20

theorem idealOnly :
    Ideal.share given 20=some ⟨1,2⟩ ∧ Ideal.share given 21=some ⟨1,2⟩ ∧
    Ideal.share given 22=none ∧ Inside.sheet given=none ∧
    Ideal.list given=Ideal.list {given with d:=11} ∧
    Ideal.list sameTwice=Ideal.list given ∧ Ideal.list {sameTwice with receiver:=21}=none ∧
    Ideal.list (request (hist oneThing) 20)=none ∧
    Ideal.list (request (hist oneThing [wire 1 20 1 10 2 11 (.thing 1)]) 20)=none ∧
    Ideal.list (request (hist oneThing [wire 1 22 1 10 2 11 (.thing 2)]) 22)=none ∧
    Ideal.list (request (hist oneThing [wire 1 20 2 10 2 11 (.thing 2)]) 20)=none ∧
    Ideal.share (request (hist equipment [delivery]) 20) 21=some ⟨10,20⟩ ∧
    Ideal.share {given with agreement:=.written [(21,1),(20,0)]} 21=some ⟨1,1⟩ ∧
    Ideal.list {given with agreement:=.unknown}=none ∧ Ideal.list receivedGoods=none := by decide
end Dogma.Plural.External.Tests
