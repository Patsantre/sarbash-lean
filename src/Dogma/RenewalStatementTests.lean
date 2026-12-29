import Dogma.RenewalStatement
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
namespace Dogma.Renewal.Security.Statement.Tests
open Rent (lease paid due)
open Security.Tests (deed)
def face := (lease 100000 true true).first
def history (xs : List (Item Delivery)) : History := ⟨face,xs,.yes⟩
def request (n : Nat) (xs : List (Item Delivery)) (a := deed) :=
  let p := lease n true true
  result (history xs) .strict p due (file p [a])
def exactSum := {deed with anyRemainder:=false,original:=(lease 80000 true true).first}
def another := {paid with uid:=8,time:=⟨9,1⟩,what:={paid.what with units:=80000}}

theorem bound :
    bank 100001 [deed] 0=[1,50000,0,0] ∧
    request 100001 []=none ∧ request 100000 []=some .linked ∧
    request 80000 [paid]=some .linked ∧ request 80000 []=none ∧
    request 100000 [paid]=none ∧ request 0 [paid,another]=none ∧
    request 1 [paid,another]=none ∧ request 80000 [paid] exactSum=some .linked ∧
    request 100000 [] exactSum=some .released ∧
    request 80000 [paid] {deed with original:=(lease 99999 true true).first}=some .released := by
  repeat' first | apply And.intro | rfl

theorem payment :
    request 80000 [{paid with time:=⟨9,88⟩}]=some .linked ∧
    request 80000 [{paid with time:=due}]=none ∧
    request 80000 [{paid with time:=⟨10,1⟩}]=none ∧
    request 80000 [{paid with what:={paid.what with giver:=6}}]=none ∧
    request 80000 [{paid with what:={paid.what with recipient:=6}}]=none ∧
    request 80000 [{paid with what:={paid.what with forKey:=8}}]=none ∧
    request 60000 [paid,paid]=none ∧
    request 60000 [paid,{paid with uid:=9,time:=⟨8,1⟩}]=some .linked ∧
    request 60000 [paid,{paid with uid:=9,time:=⟨8,1⟩}] exactSum=some .released := by
  repeat' first | apply And.intro | rfl
end Dogma.Renewal.Security.Statement.Tests
