import Dogma.PackagePublic
import Dogma.BatchCases
import Dogma.ExchangeRatioTests
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio

namespace Tests
open Batch.Trials (sale hold cut)
def wrong := {sale 6 2 with cash:=Exchange.price 10}
def six : Contract :=
  {supply:=(sale 6 2).supply,cash:=Exchange.price 10,divisiblePrice:=true,conversion:=.uniform,
    sequence:=.calendar,due:=⟨1,9⟩}
def taken (n : Nat) := sent (details six).lot n 32 ⟨1,2⟩
def paid (n : Nat) := sent six.cash n 33 ⟨1,3⟩
def extra (n : Nat) := sent (details six).lot n 34 ⟨2,3⟩
def three := [taken 3]
def ask (c : Contract) (xs : Entries) (n : Nat) (e : EvidenceAtTrial := {}) :=
  court .accepted c {} xs cut e (priceClaim (details c) n)
def demand (c : Contract) (xs : Entries) (n : Nat) (e : EvidenceAtTrial := {}) :=
  court .accepted c {} xs cut e (goodsClaim (details c) n)
def freeze (n d : Nat) : Notice := ⟨(hold n).delivery,⟨n,d⟩⟩
def joined (i : Input) : Contract :=
  {supply:=⟨i.lot,true,false,false,[⟨.terms,i.lot.key,none,none⟩]⟩
   cash:=i.price,divisiblePrice:=true,conversion:=i.terms.back,sequence:=.advance,due:=⟨5,0⟩}
def h := ExchangeTime.Ratio.Tests.half

theorem priceTest :
    totals wrong three cut=none ∧
    inspect (stated wrong) three cut .author=.inconsistentPrice ∧
    inspect {six with conversion:=.unknown} three cut .author=.missingDistribution ∧
    inspect six three cut .author=.calculated ⟨3,0⟩ ⟨⟨0,10⟩,⟨30,6⟩,⟨30,6⟩,⟨30,6⟩⟩
      (.fixed ⟨30,6⟩) (.fixed ⟨30,6⟩) ∧
    inspect {six with conversion:=.agreed ⟨5,3⟩} three cut .author=inspect six three cut .author ∧
    inspect {six with conversion:=.agreed ⟨5,0⟩} three cut .author=.inconsistentPrice ∧
    ask six three 5=some .pass ∧ ask six three 6=some .insufficient ∧
    ask {six with conversion:=.split 3 4} three 5=some .insufficient ∧
    ask {six with conversion:=.split 3 4} three 4=some .pass ∧
    (sums six ⟨3,0⟩).acceptedPrice.exact 1=some 5 := by
  repeat' first | apply And.intro | rfl

theorem measureTest (r : Remedy) :
    choice six three cut .author r ⟨5,1⟩=some true ∧
    choice six three cut .author r ⟨6,1⟩=some false ∧
    choice six three cut .author r ⟨1,0⟩=some false ∧
    choice six [taken 3,paid 2] cut .author r ⟨5,1⟩=some true ∧
    choice six [taken 3,paid 7] cut .author r ⟨3,1⟩=some true ∧
    choice six [taken 3,paid 7] cut .author r ⟨4,1⟩=some false ∧
    choice six [taken 1] cut .author r ⟨25,3⟩=some true ∧
    choice six [taken 1] cut .author r ⟨26,3⟩=some false ∧
    choice six [taken 1] cut .author r ⟨9,1⟩=some false := by
  cases r <;> repeat' first | apply And.intro | rfl

theorem fractional :
    ask six [taken 3,paid 2] 3=some .pass ∧ ask six [taken 3,paid 2] 4=some .insufficient ∧
    ask six [taken 3,paid 7] 1=some .insufficient ∧
    inspect six [taken 1] cut .author=.calculated ⟨1,0⟩
      ⟨⟨0,10⟩,⟨10,6⟩,⟨10,6⟩,⟨50,6⟩⟩ (.fixed ⟨50,6⟩) (.fixed ⟨50,6⟩) ∧
    (sums six ⟨1,0⟩).unpaidAccepted.exact 1=none ∧
    ask six [taken 1] 1=some .pass ∧ ask six [taken 1] 2=some .insufficient ∧
    choice six three cut .narrow .suspend ⟨6,1⟩=none ∧
    choice six three cut .narrow .abandon ⟨6,1⟩=some false ∧
    choice six three cut .plusFull .suspend ⟨6,1⟩=some true ∧
    choice {six with rules:={suspend:=⟨some 4,some 7⟩}} three cut .author .suspend ⟨5,1⟩=some false ∧
    choice {six with rules:={suspend:=⟨some 4,some 7⟩}} three cut .author .suspend ⟨4,1⟩=some true := by
  repeat' first | apply And.intro | rfl

theorem served :
    reservedNow six three cut (freeze 5 1)=some ⟨30,6⟩ ∧
    reservedNow six three cut (freeze 6 1)=none ∧
    againstHold six three cut 5 (freeze 5 1)=some .pass ∧
    againstHold six three cut 6 (freeze 5 1)=some .insufficient ∧
    againstHold six three cut 5 {freeze 5 1 with delivery:=(Batch.Trials.stand 5).delivery}=none ∧
    reservedNow six [taken 3,extra 2] cut (freeze 5 1)=some ⟨10,6⟩ ∧
    againstHold six [taken 3,extra 2] cut 8 (freeze 5 1)=some .pass ∧
    againstHold six [taken 3,extra 2] cut 9 (freeze 5 1)=some .insufficient ∧
    againstHold six [taken 3,extra 3] cut 10 (freeze 5 1)=some .pass := by
  repeat' first | apply And.intro | rfl

theorem changedOrder :
    let forward := {six with sequence:=Sequence.advance}
    let wait := {six with sequence:=Sequence.afterAll}
    ask forward [] 10 {pending:=some (taken 6),physicallyTransferred:=true}=some .insufficient ∧
    ask forward [taken 6] 10=some .pass ∧ ask forward [taken 6,paid 1] 10=some .amount ∧
    ask wait three 5=some .early ∧ ask wait [taken 3,extra 3] 10=some .pass ∧
    demand six [] 3 {pending:=some (paid 5),physicallyTransferred:=true}=some .insufficient ∧
    demand six [paid 5] 3=some .pass ∧ demand six [paid 5] 4=some .insufficient ∧
    demand six [paid 10] 6=some .pass ∧
    court .accepted six {} three cut {} {priceClaim (details six) 5 with against:=0}=some .wrongParty ∧
    ask six [{taken 3 with deal:=17}] 5=none ∧ ask six [taken 3,taken 3] 10=none ∧
    ask six [extra 3] 5=some .pass ∧
    court .accepted six {} [extra 3] ⟨2,2⟩ {} (priceClaim (details six) 5)=some .insufficient := by
  repeat' first | apply And.intro | rfl

theorem bridge :
    h.read=some ⟨⟨0,40⟩,80⟩ ∧ read (joined h) h.history h.now=some ⟨0,40⟩ ∧
    h.valuation ⟨⟨0,40⟩,80⟩=some (sums (joined h) ⟨0,40⟩) ∧
    (sums (joined h) ⟨0,40⟩).bought.exact 1=some 50 ∧
    (sums (joined h) ⟨0,40⟩).missingPrice.exact 1=some 40 ∧
    (sums (joined h) ⟨0,40⟩).unpaidAccepted.exact 1=some 0 := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Exchange.Batch.Package
