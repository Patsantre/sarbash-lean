import Dogma.OffsetCourt
import Dogma.OffsetPrescriptionTests
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 30000

namespace Dogma.Offset.Hearing.Opinion.Limit.Court.Examples
open Opinion.Trials (entry full)
open Hearing.Examples (atDay)
open Limit.Trials (claim suit)
def invoice := entry (claim 3 (some (atDay 2)) none)
def reply (t : Moment) : Plea := ⟨15,invoice.d.active.b,2,t⟩
def earlier := reply ⟨3,1⟩
def now := reply ⟨3,3⟩
def later := reply ⟨3,4⟩
def hearing (xs : List Plea) : Suit :=
  ⟨15,invoice.d.active.b,1,2,atDay 3,atDay 2,atDay 2,⟨3,3⟩,.yes,xs,invoice,full⟩

theorem priority :
    inspect (hearing [])=some (.enforceable,0,0) ∧
    inspect (hearing [earlier])=some (.timeBarred,0,0) ∧
    inspect (hearing [now])=some (.timeBarred,0,0) ∧
    inspect (hearing [later])=some (.enforceable,0,0) ∧
    firstReply (hearing [now,later,earlier])=some ⟨3,1⟩ ∧
    firstReply (hearing [earlier,later,now])=some ⟨3,1⟩ ∧
    debit (mode .author) (live (hearing [])) full ⟨3,3⟩=8 ∧
    inspect (hearing [{now with byParty:=1}])=some (.enforceable,0,0) ∧
    inspect (hearing [{now with docket:=16}])=some (.enforceable,0,0) ∧
    inspect (hearing [{now with bond:={now.bond with units:=11}}])=some (.enforceable,0,0) ∧
    inspect (hearing [{now with bond:={now.bond with deal:=19}}])=some (.enforceable,0,0) := by
  repeat' first | apply And.intro | rfl

theorem excluded :
    (suit (some 0)).onDay 3=.timeBarred ∧
    inspect (hearing [reply (atDay 0)])=none ∧
    inspect {hearing [earlier] with opened:=⟨3,2⟩}=none ∧
    inspect {hearing [now] with opened:=⟨3,2⟩}=some (.timeBarred,0,0) ∧
    inspect {hearing [] with complete:=.unknown}=none ∧
    inspect {hearing [] with defendant:=1}=none ∧
    inspect {hearing [] with bond:={invoice.d.active.b with key:=11}}=none ∧
    inspect {hearing [] with last:=⟨2,2⟩}=none ∧
    inspect {hearing [] with due:=⟨2,1⟩}=none ∧
    inspect {hearing [] with facts:={full with title:=false}}=none ∧
    inspect {hearing [] with facts:={full with obstacle:=true}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Hearing.Opinion.Limit.Court.Examples
