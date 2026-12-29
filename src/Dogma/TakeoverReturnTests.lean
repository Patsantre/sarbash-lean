import Dogma.TakeoverReturn
import Dogma.TakeoverDemandTests
import Dogma.SecondaryOppositionTests
set_option autoImplicit false
set_option maxHeartbeats 14500000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.Return.Tests
open Secondary Secondary.Triangle
open Takeover.Tests (simple a postponed late)
open Triangle.Tests (priorForty full money)
open Opposition.Tests (charge old)
open Notice.Tests (warn joinAt)
def paid := priorForty
def cause : Grounding := ⟨a,3,2,paid.actual,⟨10,0⟩,.yes⟩
def writ : Notice.Suit := ⟨51,17,⟨8,0⟩,paid.x.demand⟩
def letters : Notice.File := ⟨some writ,[warn 4],[],.yes⟩
def joined (j : Nat) := {letters with joins:=[joinAt j]}
def assess (n : Nat) (f := letters) (b := cause) (m := old) (v := Warning.Horizon.paid) :=
  ask simple v paid f b (charge paid n) m
theorem oneDebt :
    ledger paid 100=some ⟨100,40,15,60,45,0,15⟩ ∧
    assess 45=some (.defence .yes) ∧ assess 46=none ∧
    assess 45 {letters with suit:=none}=some (.defence .no) ∧
    assess 45 (joined 3)=some (.defence .no) ∧
    assess 45 {joined 3 with letters:=[]}=some (.defence .yes) ∧
    assess 45 (joined 6)=some (.defence .yes) ∧
    assess 45 (joined 6) cause old .review=some (.defence .no) ∧
    assess 45 {letters with complete:=.unknown}=none ∧
    assess 45 {letters with suit:=some {writ with what:=full.x.demand}}=none ∧
    assess 45 letters cause {old with heldThen:=.unknown}=some (.defence .unknown) ∧
    assess 45 letters cause {old with holder:=3}=none := by
  repeat' first | apply And.intro | rfl

def byBasis (b : Grounding) := assess 45 letters b
theorem origin :
    byBasis {cause with right:=.no}=some (.basis .no) ∧
    byBasis {cause with right:=.unknown}=some (.basis .unknown) ∧
    byBasis {cause with right:=.conflict}=some (.basis .conflict) ∧
    byBasis {cause with who:=2,against:=3}=none ∧
    byBasis {cause with text:={a with ref:={a.ref with version:=3}}}=none ∧
    byBasis {cause with paid:=money 45}=none ∧
    byBasis {cause with paid:={paid.actual with uid:=43}}=none ∧
    byBasis {cause with assessed:=⟨9,4⟩}=none ∧
    byBasis {cause with assessed:=⟨11,2⟩}=none ∧
    ask (postponed late) .paid paid letters cause (charge paid 45) old=none ∧
    ask simple .paid paid letters cause {charge paid 45 with first:=.unknown} old=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Return.Tests
