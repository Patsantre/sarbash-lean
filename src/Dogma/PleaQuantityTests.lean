import Dogma.PleaQuantity
import Dogma.PleaBargainTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Dogma.Personal.Plea.Bargain.Tests
def pair (n : Nat) :=
  let f := contract {sale with price:=2} n
  {f with record:={f.record with events:=[got 1]}}
def openGoods (x : History) := (single x).map fun r => r.article.openAmount
theorem identicalCash :
    openGoods (pair 1)=some 0 ∧ ask (pair 1) 1=none ∧
    ask (pair 1) 0=some ⟨8,0,0,true,2⟩ ∧
    openGoods (pair 2)=none ∧ ask (pair 2) 1=some ⟨8,1,1,true,1⟩ ∧
    ask (pair 2) 2=none ∧ ask (pair 3) 0=none ∧
    openGoods (contract {sale with price:=2} 1)=some 1 ∧
    ask (contract {sale with price:=2} 1) 2=some ⟨8,2,2,true,0⟩ := by
  repeat' first | apply And.intro | rfl

def substitute :=
  {pair 2 with record:={(pair 2).record with terms:={sale with price:=1}}}
theorem alterations :
    ask {pair 2 with quantity:=1} 0=none ∧
    ask {pair 2 with buyer:=(pair 1).buyer} 1=none ∧
    ask {pair 2 with seller:=(pair 1).seller} 1=none ∧
    ask {pair 2 with exempt:=true} 0=none ∧
    ask {pair 2 with supplyDay:=2} 1=none ∧
    ask {substitute with quantity:=1} 0=none ∧ ask substitute 0=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Plea.Bargain.Tests
