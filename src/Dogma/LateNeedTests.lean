import Dogma.LateNeedCost
import Dogma.ReplaceTrials
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Redress.Delay.Need.Tests
open Injury.Replace.Trials (contract newDeal)
open Fault.Trials (day)

def stamp (n : Nat) := Moment.mk 8 n
def due : Calendar := ⟨contract.duty,stamp 0,[],[]⟩
def notice : Release.Refusal := ⟨4,6,6,2,stamp 6,false,true⟩
def d := {newDeal with agreed:=stamp 2,known:=stamp 2}
def item : Item Delivery := ⟨71,12,stamp 3,⟨77,11,6,.thing 81,1⟩⟩
def story : History := ⟨due,1,.receipt d 77 item,.yes,stamp 4,some notice⟩
def arrived (u : Item Delivery) := {story with why:=.receipt d 77 u}
def pact := {story with why:=.agreement d}
def right (x : History) (t := day 11) := (option x t,refuses x t,remains x t)
def stopped := {contract with stopped:=stamp 6,known:=stamp 7}
def quotes (x := story) (y := stopped) (z := d) :=
  let report (m) := (amounts x y z (day 11) m).map Injury.Replace.Report.additional
  (report .subsequent,report .fromBreach)
def obstacle (n : Nat) : Span := ⟨due.debt,⟨0,1⟩,stamp n,stamp 7,true,false⟩

theorem substitution :
    right story (stamp 3)=(false,false,false) ∧
    right story (stamp 4)=(true,false,true) ∧
    right story (stamp 6)=(true,true,false) ∧
    right {story with letter:=none}=(true,false,true) ∧
    right pact=(true,true,false) ∧
    right {story with connection:=.no}=(false,false,false) ∧
    right {pact with connection:=.unknown}=(false,false,false) ∧
    right {pact with why:=.agreement {d with comparable:=.unknown}}=(false,false,false) ∧
    right {pact with why:=.agreement {d with oldDeal:=91}}=(false,false,false) ∧
    right {story with plan:={due with barriers:=[obstacle 2]}}=(false,false,false) ∧
    right {story with plan:={due with barriers:=[obstacle 3]}}=(false,false,false) ∧
    right {pact with plan:={due with barriers:=[obstacle 3]}}=(true,true,false) ∧
    right {story with plan:={due with stops:=[(⟨0,1⟩,stamp 5)]}}=(true,false,false) := by
  repeat' first | apply And.intro | rfl

theorem changed :
    right (arrived {item with deal:=4})=(false,false,false) ∧
    right (arrived {item with time:=stamp 2})=(false,false,false) ∧
    right (arrived {item with what:={item.what with giver:=2}})=(false,false,false) ∧
    right (arrived {item with what:={item.what with recipient:=3}})=(false,false,false) ∧
    right (arrived {item with what:={item.what with units:=2}})=(false,false,false) ∧
    right (arrived {item with what:={item.what with forKey:=6}})=(false,false,false) ∧
    right (arrived {item with what:={item.what with object:=.thing 80}})=(false,false,false) ∧
    quotes story=([],[3]) ∧ quotes pact=([],[3]) ∧
    quotes {story with letter:=none}=([],[]) ∧
    quotes story {stopped with caused:=.unknown}=([],[]) ∧
    quotes story {stopped with stopped:=stamp 7}=([],[]) ∧
    quotes story stopped {d with each:=15}=([],[]) ∧
    quotes {story with connection:=.no}=([],[]) := by
  repeat' first | apply And.intro | rfl



def trees := {due with debt:={due.debt with object:=.thing 990}}
def garment := {due with debt:={due.debt with object:=.work 150}}
def event (c : Calendar) (id : Key) : Occasion := ⟨id,stamp 3,c.debt,6⟩
def strict (c : Calendar) (id : Key) (e : Occasion) (useLost := Evidence.yes) :=
  {story with plan:=c,why:=.date id e,connection:=useLost}
theorem purpose :
    right (strict trees 21 (event trees 21))=(true,true,false) ∧
    right (strict garment 33 (event garment 33))=(true,true,false) ∧
    right (strict garment 33 (event garment 34))=(false,false,false) ∧
    right (strict garment 33 (event trees 33))=(false,false,false) ∧
    right (strict trees 21 (event trees 21) .no)=(false,false,false) ∧
    right (strict trees 21 {event trees 21 with ended:=stamp 0})=(false,false,false) ∧
    right (strict trees 21 {event trees 21 with ended:=stamp 5})=(false,false,false) ∧
    right (strict {trees with barriers:=[{obstacle 2 with debt:=trees.debt}]}
      21 (event trees 21))=(false,false,false) := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Delay.Need.Tests
