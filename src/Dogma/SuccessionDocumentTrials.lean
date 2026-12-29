import Dogma.SuccessionDocument
import Dogma.SuccessionOrderTests
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.SuccessionOrder.Document.Trials
open Personal Personal.Promise ContinuationThing
open ContinuationThing.Tests SuccessionOrder.Tests
open Personal.Transfer.Collateral.Damage Current

def actual (who slot : Nat) : Item Delivery :=
  ⟨93,11,⟨5,slot⟩,⟨7,who,1,.thing 42,1⟩⟩
def given (h : History) (who slot : Nat) :=
  {h with xs:=⟨[],[actual who slot]⟩}
def hand := given sub 4 2
def join := given merged 4 2
def changeSubject (h : History) (b : Bond) : History :=
  let f := h.i.file.payment
  {h with i:={h.i with file:={h.i.file with payment:={f with secured:=b}}}}
def now := changeSubject hand (article 2)
def reorganized := changeSubject join (article 2)
def copy : Copy := ⟨100,2,1,hand.deed.effectiveFrom,.subsidiary,some 5,article 2⟩
def wrongThing := changeSubject now {article 2 with object:=.thing 43}
def wrongKey := changeSubject now {article 2 with key:=70}
def claimed (q n : Nat) := some {(asked 6 q) with dialog:=⟨call q 6,some (refusal q n)⟩}
def ask (c : Copy) (h : History) (n : Nat) (who : Nat := 4) :=
  file c h (proven 6) (claimed who 3) readBoth n
def old (h : History) := evaluate h (proven 6) (claimed 4 3) .uncovered 3
def baseAnswer : Report := ⟨.subsidiary,some (.live carried),money 5,cash 3,cash 3⟩

theorem reproduce :
    hand.i.file.payment.secured.object = .money 1 ∧
    now.original.object = .thing 42 ∧ now.i.file.payment.secured = now.original ∧
    wrongThing.i.file.payment.secured.object = .thing 43 ∧
    wrongKey.i.file.payment.secured.key = 70 ∧
    old now = baseAnswer ∧ old hand = baseAnswer ∧ old wrongThing = baseAnswer ∧
    old wrongKey = baseAnswer ∧ status join = status reorganized := by
  repeat' first | apply And.intro | rfl

theorem follow :
    heir5.death.happened = ⟨5,1⟩ ∧ review copy now = some (.subsidiary,.live carried) ∧
    carried.original.debtor = 0 ∧ carried.original.units = 2 ∧
    carried.current.debtor = 4 ∧ carried.current.units = 1 ∧
    decideCase copy now (proven 6) (claimed 4 3) .uncovered 3 = some baseAnswer ∧
    ask copy now 3 = cash 3 ∧ ask copy now 4 = none ∧ ask copy now 3 0 = none ∧
    ask copy (given now 4 1) 3 = none ∧ ask copy (given now 0 2) 3 = none ∧
    review copy reorganized = some (.subsidiary,.live (balance5 (Company.atChange merge5 4))) ∧
    ask copy reorganized 3 = cash 3 ∧ ask copy reorganized 4 = none ∧
    ask copy (changeSubject same (article 2)) 3 0 = cash 3 := by
  repeat' first | apply And.intro | rfl

theorem fullRecord :
    Original copy now ∧
    Permissible now (proven 6) (claimed 4 3) readBoth 3 ⟨1,2,100,7,.money 1,3⟩ ∧
    ¬Permissible now (proven 6) (claimed 4 3) readBoth 4 ⟨1,2,100,7,.money 1,4⟩ := by
  have k := (claim_iff copy now (proven 6) (claimed 4 3) readBoth 3 ⟨1,2,100,7,.money 1,3⟩).mp rfl
  exact ⟨k.1,k.2,fun h => Option.noConfusion
    (show none = some _ from (claim_iff ..).mpr ⟨k.1,h⟩)⟩

theorem deny :
    ask copy wrongThing 3 = none ∧ ask copy wrongKey 3 = none ∧ ask copy hand 3 = none ∧
    ask copy (changeSubject reorganized {article 2 with key:=70}) 3 = none ∧
    ask copy (changeSubject now {article 2 with source:=9}) 3 = none ∧
    ask copy (changeSubject now {article 2 with units:=1}) 3 = none ∧
    ask copy (changeSubject now {article 2 with debtor:=4}) 3 = none ∧
    ask {copy with number:=101} now 3 = none ∧ ask {copy with signedBy:=3} now 3 = none ∧
    ask {copy with forCreditor:=9} now 3 = none ∧
    ask {copy with ceiling:=some 9} now 3 = none ∧
    ask {copy with order:=.solidary} now 3 = none ∧
    ask {copy with initial:={article 2 with object:=.thing 43}} wrongThing 3 = none ∧
    review copy wrongKey = none ∧
    decideCase copy wrongThing (proven 6) (claimed 4 3) .uncovered 3 = none := by
  repeat' first | apply And.intro | rfl

theorem anyClaim (c v p w n) :
    file c wrongThing v p w n = none ∧ file c wrongKey v p w n = none := by
  have a : wrongThing.i.file.payment.secured ≠ wrongThing.original := by decide
  have b : wrongKey.i.file.payment.secured ≠ wrongKey.original := by decide
  exact ⟨(exclude c a).2.2 _ _ _ _,(exclude c b).2.2 _ _ _ _⟩
end Dogma.SuccessionOrder.Document.Trials
