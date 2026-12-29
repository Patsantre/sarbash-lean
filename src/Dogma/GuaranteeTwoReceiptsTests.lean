import Dogma.GuaranteeTwoReceipts
import Dogma.GuaranteeCostAuditTests
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 22000
namespace Dogma.Guarantee.Match.Two.Trial
open Cost.Audit.Tests (stamp note)
def first : Item Dogma.Delivery := ⟨27,7,⟨7,2⟩,⟨11,2,1,.money 1,100⟩⟩
def second := Ledger.money 28 12 2 8 100
def file : File := ⟨{Cost.Trials.book with history:=[second]},builder,Guarantee.order,1,150,
  [first],[Cost.Audit.Tests.stamp 8 9,note 8 9],Cost.Trials.usual⟩

theorem change :
    risk file=some ⟨200,100,50,0⟩ ∧
    risk {file with given:=[]}=some ⟨100,100,0,0⟩ ∧
    risk {file with initial:=200}=some ⟨200,100,0,0⟩ ∧
    risk {file with initial:=99}=none ∧
    risk {file with given:=[{first with what:={first.what with units:=60}}]}=some ⟨160,100,10,0⟩ ∧
    risk {file with pact:=Cost.Trials.coveredByBank}=some ⟨200,0,0,100⟩ ∧
    risk {file with x:={file.x with history:=[]}}=some ⟨100,0,0,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem separation :
    risk {file with given:=[{first with uid:=8}]}=none ∧
    risk {file with given:=[{first with uid:=28}]}=none ∧
    risk {file with given:=[{first with what:={first.what with recipient:=3}}]}=none ∧
    risk {file with x:={file.x with history:=[{second with what:={second.what with beneficiary:=2}}]}}=none ∧
    risk {file with given:=[{first with time:=⟨12,3⟩}]}=none ∧
    risk {file with documents:=[]}=none ∧
    risk {file with pact:={file.pact with obligor:=1}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Match.Two.Trial
