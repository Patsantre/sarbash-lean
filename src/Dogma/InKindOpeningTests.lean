import Dogma.InKindOpeningQuestion
import Dogma.InKindNextTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.InKindNext.Opening
open Secondary Secondary.Means.Instant Offset

namespace Trials
open InKindNext.Tests (pactCase rel facts)
open Takeover.Order.Tests (law)



def orders : List Register.Event :=
  [Tests.delivery 61 ⟨1,5⟩ 61,Tests.delivery 37 ⟨1,6⟩ 62]

def paper : Item Statement := ⟨71,18,⟨1,8⟩,⟨1,2,7,8,1,none⟩⟩
def announce (position := 0) (to := 2) (id := 72) : Register.Event :=
  ⟨id,18,⟨2,position⟩,.delivery 71 to⟩

def issue (log : List Register.Event) (quantity := 1) (refusal := 1) (request := 1)
    (amount := 1) (second := 3) : File :=
  let req : Call := ⟨63,17,⟨2,1⟩,⟨2,1,7,request,some ⟨5,9⟩⟩⟩
  let msg : Answer := ⟨64,17,⟨4,1⟩,⟨63,2,1,refusal,some ⟨5,9⟩⟩⟩
  let book : Docket :=
    {relation := rel, facts := facts quantity, history := ⟨req,some msg⟩, entries := log,
     papers := fun k => if k = 71 then some paper else none, bank := Test.bank 100}
  ⟨pactCase,law [],{},book,⟨65,17,⟨6,5⟩,⟨1,second,7,63,31,amount⟩⟩,.yes⟩

def events (position := 0) (to := 2) := orders ++ [announce position to]
def sent (pos : Nat) := issue (events pos)
def w : World := ⟨true,true,false,false⟩

def summary (f : File) :=
  match assess f w with
  | some (.amount r) => some (r.first.principalLeft,r.first.cash,r.first.net,
      r.later,r.last.principalLeft,r.available,r.eligible.block.lo,r.eligible.block.hi)
  | _ => none

theorem firstCut :
    priorOK (sent 0) = false ∧ question (sent 0) = some (.ordinary none) ∧
    summary (sent 0) = some (1,98,1,0,1,0,1,1) ∧ inquire (sent 0) = some .yes ∧
    assess (issue (events 0) 1 2 2) w = some (.tooMuch 1) ∧
    inquire (issue (events 0) 1 1 1 2) = some .no ∧
    assess (issue (orders ++ [Tests.delivery 1 ⟨1,7⟩ 73,announce])) w = some .spent := by
  repeat' first | apply And.intro | rfl

theorem onePosition :
    inquire (sent 1) = none ∧
    summary (sent 2) = some (2,98,0,1,1,0,0,1) ∧ inquire (sent 2) = some .unknown ∧
    summary (issue (events 2) 1 2 2) = some (2,98,0,1,1,0,1,1) ∧
    inquire (issue (events 2) 1 2 2) = some .yes ∧
    inquire (issue (events 0 ++ [Tests.delivery 1 ⟨6,4⟩ 73])) = some .no ∧
    inquire (issue (events 0 ++ [Tests.delivery 1 ⟨6,5⟩ 73])) = none ∧
    inquire (issue (events 0 ++ [Tests.delivery 1 ⟨6,6⟩ 73])) = some .yes := by
  repeat' first | apply And.intro | rfl

theorem notice :
    summary (issue orders) = some (2,98,0,0,2,1,0,0) ∧
    summary (issue (events 0 3)) = summary (issue orders) ∧
    inquire (issue (events 0 3)) = some .no ∧
    inquire (issue (events 0) 1 1 1 1 2) = none ∧
    inquire (issue (orders ++ [announce 0 2 63])) = none ∧
    inquire (issue (events 0 ++ [announce 2 2 72])) = none ∧
    summary (issue (events 0 ++ [announce 2 2 73]) 2) =
      some (1,98,1,0,1,1,0,0) ∧
    inquire (issue (events 0 ++ [announce 2 2 73]) 2) = some .no := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Assumption.Takeover.InKindNext.Opening
