import Dogma.OffsetFund
import Dogma.OffsetRegisterTests
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 30000
namespace Dogma.Offset.Register.Audit.Fund.Example
open Register.Tests (source receipt)

def fee : Charge := ⟨20,17,1,2,9⟩
def wire : Event := ⟨37,17,⟨2,1⟩,.payment ⟨20,1,2,.money 9,2⟩⟩
def tape := [wire,receipt 42 131 3 1,receipt 43 133 3 2]
def views (c s : Evidence) (f:=fee) (es:=tape) :=
  (tracks source ⟨f,c,s⟩ .filed {} es [⟨3,1⟩,⟨3,2⟩]).map fun rs =>
    rs.map fun h => (h.1,h.2.map fun z => z.map fun p =>
      let l := p.1.ledger
      (l.money 20,l.offset 20,l.offset 21,l.offset 10,p.1.failure.isSome))
def holds := [some (2,0,0,0,false),some (2,0,3,3,false)]
def noBar := [some (2,3,0,3,false),some (2,3,2,5,false)]
theorem trials :
    views .yes .yes=some [((true,true),holds)] ∧
    views .unknown .yes=some [((false,true),noBar),((true,true),holds)] ∧
    views .yes .unknown=some [((true,false),noBar),((true,true),holds)] ∧
    views .unknown .unknown=some [((false,false),noBar),((false,true),noBar),
      ((true,false),noBar),((true,true),holds)] ∧
    views .yes .conflict=some [] ∧
    views .yes .yes {fee with key:=72}=none ∧
    views .yes .yes {fee with payer:=2}=none ∧ views .yes .yes {fee with holder:=8}=none ∧
    views .yes .yes {fee with currency:=2}=none ∧
    views .yes .yes {fee with deal:=27}=none := by
  repeat' first | apply And.intro | rfl

theorem leftFee :
    let total (protect : Bool) := do
      let r := adapted source 20 (true,protect)
      let y ← Detail.audit .filed r {} tape ⟨3,2⟩
      let a ← left r y.1.ledger 20
      let b ← left r y.1.ledger 21
      let p ← left r y.1.ledger 10
      return (a,b,p)
    total true=some (6,5,2) ∧ total false=some (3,6,0) := by
  exact ⟨rfl,rfl⟩
end Dogma.Offset.Register.Audit.Fund.Example
