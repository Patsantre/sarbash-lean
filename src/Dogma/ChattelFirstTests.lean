import Dogma.ChattelFirst
import Dogma.ChattelPriorityTests
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace Dogma.Redress.Chattel.Price.Queue.First.Tests
open Chattel.Trials (a b late f req machine)
open Price.Tests (cash)
open Queue.Tests (older other both)
open Exchange (sent)

def mid := other {b with low:=⟨5,0⟩, high:=⟨7,0⟩}
def newest (u : Nat) : Suit :=
  let new := machine 8 81 8 8 (some ⟨9,u⟩)
  let third := {new with debt:={new.debt with deal:=6}}
  ⟨⟨third,{cash with debtor:=8,deal:=6,key:=46},1,{}⟩,req third⟩
def tape := both++[sent (newest 0).sale.price 100 34 ⟨8,4⟩]
def outcome (v : Reach) (k : ProofState) (s : Suit) (u : Nat) :=
  let ss := [older,s,newest u]
  let run := choose v .rights .filing k f ss tape
  (run older,run s,run (newest u))

theorem third :
    legal .filing f [older,mid,newest 0] tape=true ∧
    candidates [a,mid.sale.x,(newest 0).sale.x]=[a,mid.sale.x] ∧
    outcome .possible .pending mid 0=(none,none,none) ∧
    outcome .everyone .pending mid 0=(none,none,none) ∧
    outcome .possible .impossible mid 0=(none,some .suit,none) ∧
    outcome .everyone .impossible mid 0=(none,none,some .suit) ∧
    outcome .everyone .impossible mid 1=(none,none,none) ∧
    outcome .everyone .impossible mid 3=(none,some .suit,none) ∧
    outcome .everyone .impossible (other late) 0=(some .creation,none,none) ∧
    outcome .possible .impossible (other late) 0=(some .creation,none,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Chattel.Price.Queue.First.Tests
