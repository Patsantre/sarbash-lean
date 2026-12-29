import Dogma.BankChosenTrace
import Dogma.EntireBankTests
import Dogma.BankPathTests
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace Dogma.Venue.Bank.Selection.ServiceRisk.Tests
open Path.Tests (order mid main personal endDay)

def branch := {a with office:=.unit}
def orderAt := {order with what:={order.what with destination:=branch}}
def row (r : Item Path.Row) := {r with what:={r.what with instruction:=orderAt}}
def ledger (site : Option Nat) : Path.File :=
  ⟨via [branch] site,orderAt,some endDay,[row mid,row main,row personal]⟩
def ordinary := ledger none
def appointed := ledger (some 93)
def visit (site : Option Nat) (v : Voice) :=
  atPlace v true (ledger site).c branch

theorem office :
    risk true ordinary.c branch=some 20 ∧
    risk false ordinary.c branch=none ∧
    institution true .choice ordinary.c branch=none ∧
    answers .quote .all false ordinary.c=[33] ∧
    answers .explanation .all false ordinary.c=[] ∧
    visit none .quote=some 20 ∧ visit none .explanation=none ∧
    risk true appointed.c branch=some 20 ∧
    answers .explanation .all false appointed.c=[93] ∧
    visit (some 93) .quote=none ∧ visit (some 93) .explanation=none ∧
    risk true (via [branch,Selection.Tests.otherParty]) branch=none ∧
    risk true (via [branch,{Selection.Tests.otherParty with institution:=101}]) branch=some 20 ∧
    risk true (via [branch,{branch with client:=21}]) branch=none ∧
    risk true ordinary.c {branch with chosenBy:=10}=none ∧
    risk true (via [{branch with chosenBy:=10}]) {branch with chosenBy:=10}=none := by
  repeat' first | apply And.intro | rfl

def report (f : Path.File) (t : Moment) :=
  (audit true f t).map fun z => (Path.credit .bankEntry z,Path.credit .clientEntry z)

def test (p : Posting) := report {ordinary with rows:=
    [row mid,row {main with what:={main.what with entry:=p}}]} endDay

theorem booking :
    report ordinary ⟨2,2⟩=some (0,0) ∧
    report ordinary ⟨2,3⟩=some (0,0) ∧
    report ordinary ⟨3,1⟩=some (100,0) ∧
    report ordinary ⟨4,1⟩=some (100,100) ∧
    report appointed ⟨3,1⟩=some (100,0) ∧
    report {appointed with rows:=[row mid,main]} endDay=none ∧
    test posting=some (100,0) ∧
    test {posting with toAccount:=120}=none ∧
    test {posting with payer:=11}=none ∧
    test {posting with toBank:=200}=none ∧
    test {posting with beneficiary:=21}=none ∧
    test {posting with amount:=99}=none ∧
    report {ordinary with rows:=[row main,row main]} endDay=none ∧
    audit false ordinary endDay=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Venue.Bank.Selection.ServiceRisk.Tests
