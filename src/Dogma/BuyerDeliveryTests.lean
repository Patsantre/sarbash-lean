import Dogma.BuyerDelivery
import Dogma.ReturnedPower
set_option autoImplicit false
namespace Dogma.Alternative.Buyer.Receipt

def goods : Quality.Event := ⟨⟨71,17,⟨5,1⟩,⟨17,10,20,.thing 4,1⟩⟩,9,true⟩
def chooseAt (i : Act) (k : Nat) := oral 1 20 10 i 5 k
def tryAt (i : Act) (k : Nat) (d := Evidence.yes) (e := goods) :=
  options e d (sample 15) [chooseAt i k] lateCut

theorem three :
    tryAt lower 2=some [(true,some (.price 15))] ∧
    tryAt refund 2=some [(true,some (.expenses 15))] ∧
    tryAt fixDefect 2=some [(true,some (.remove ⟨25,0⟩ 0))] ∧
    tryAt lower 0=some [(true,some .undecided)] ∧ tryAt lower 1=none ∧
    tryAt lower 2 .yes {goods with received:=false}=none ∧
    tryAt lower 2 .yes {goods with act:={goods.act with what:={goods.act.what with recipient:=30}}}=none ∧
    tryAt lower 2 .yes {goods with act:={goods.act with uid:=11}}=none ∧
    tryAt lower 2 .yes {goods with act:={goods.act with uid:=1}}=none ∧
    tryAt lower 2 .unknown=some [(false,none),(true,some (.price 15))] ∧
    tryAt lower 2 .no=some [(false,none)] ∧ tryAt lower 2 .conflict=some [] := by
  repeat' first | apply And.intro | rfl

def seller := Returned.supply remedies lower ⟨30,1⟩ 41
def oldRoute (e : Event) :=
  match state {} remedies ⟨30,2⟩ [e] with
  | some (.fixed x) => response (sample 15) x.what.act x.time ⟨30,2⟩
  | _ => none

theorem onlyBuyer :
    oldRoute seller=some (.price 15) ∧
    choose (sample 15) .defective [seller] ⟨30,2⟩=none ∧
    options goods .yes (sample 15) [seller] ⟨30,2⟩=some [(true,none)] ∧
    options goods .yes (sample 15) [seller,chooseAt refund 2] ⟨30,2⟩=
      some [(true,some (.expenses 15))] := by
  repeat' first | apply And.intro | rfl

end Dogma.Alternative.Buyer.Receipt
