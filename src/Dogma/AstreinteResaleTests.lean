import Dogma.AstreinteResaleLaw
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Dogma.Injury.Resale.After.Tests

def late : History := ⟨next,⟨11,2⟩,⟨11,3⟩,0,false,true,true⟩
def stock := {late with stock:=1}
def replaced := {stock with canUseStock:=true}

def pay (n : Nat) := {Choice.send n with time:=⟨11,4⟩}
def restore (n : Nat) := {Choice.repay n with time:=⟨11,5⟩}
def fee (n : Nat) : Item Delivery := ⟨59,4,⟨11,6⟩,⟨22,2,6,.money 1,n⟩⟩
def ask (h := late) (xs : List (Item Delivery) := []) (n := 11) (q := true) :=
  (together h q n xs).map fun r =>
    (r.1.openAmount,r.2.1.credited,r.2.1.openAmount,r.2.2)

theorem stockMatters :
    court=some .creation ∧ assessed late=some 50000 ∧
    ask late=some (11,0,5,some 5) ∧ ask stock=ask late ∧
    ask replaced=some (11,0,5,none) ∧
    ask {late with causal:=false}=ask replaced ∧ ask {late with liable:=false}=ask replaced ∧
    ask {late with second:={next with creditor:=2}}=none ∧
    ask {late with second:={next with object:=.thing 82}}=none ∧
    ask {late with second:={next with debtor:=9}}=none ∧
    ask {late with second:={next with key:=22}}=none ∧
    ask {late with arrival:=⟨10,1⟩}=none ∧
    ask {late with arrival:=⟨10,2⟩}=none ∧
    ask {late with arrival:=⟨10,1⟩,relay:=⟨10,2⟩}=some (0,0,0,none) ∧
    ask {late with relay:=late.arrival}=none := by
  repeat' first | apply And.intro | rfl

theorem promptDelivery :
    ask {late with arrival:=⟨10,2⟩,relay:=⟨10,3⟩}=some (0,0,0,none) ∧
    ask {late with arrival:=⟨10,2⟩,relay:=⟨11,3⟩}=none ∧
    ask {late with relay:=⟨11,8⟩}=none ∧
    ask {late with relay:=⟨11,4⟩}=none ∧
    ask {late with stock:=0,canUseStock:=true}=some (11,0,5,some 5) ∧
    ask late [pay 4,restore 3,fee 8]=some (3,4,1,some 2) ∧
    ask late [pay 4,restore 3,fee 9]=some (2,4,1,some 2) := by
  repeat' first | apply And.intro | rfl

theorem net :
    ask late [pay 2]=some (11,2,3,some 5) ∧
    ask late [pay 5]=some (11,5,0,some 5) ∧
    ask late [pay 2,restore 2,fee 7]=some (4,2,3,some 3) ∧
    ask late [pay 2,restore 2]=some (11,2,3,some 3) ∧
    ask late [pay 2,restore 2] 0=some (0,2,3,some 3) ∧
    ask late [pay 2,restore 2] 0 false=some (0,2,3,some 3) ∧
    ask late [pay 2,restore 2] 11 false=none ∧
    ask late [pay 2,fee 7]=some (4,2,3,some 5) ∧
    ask late [pay 2,{restore 2 with uid:=57}]=none ∧
    ask late [pay 2,restore 2,{fee 7 with uid:=51}]=none ∧
    ask late [pay 2,restore 2,{fee 7 with time:=⟨11,5⟩}]=none ∧
    ask late [{pay 2 with what:={(pay 2).what with recipient:=7}}]=none ∧
    ask late [restore 2,pay 2]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Resale.After.Tests
