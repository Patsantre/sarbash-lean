import Dogma.RankMovement
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Rank.Series.Movement.Tests
open Banks
def claim := {pact with junior:={pact.junior with units:=40},terms:=.priority 40}
def intent : Item Pursuit := ⟨6,2,⟨5,0⟩,ask⟩
def journal := [deposit 1 1 40,transfer 2 2 12 1,transfer 3 3 28 1]
def summary (c : Pact) (a : Option (Item Pursuit)) (t := cut) :=
  (review .account c journal t a).map fun r =>
    (r.1.ledger.juniorOpen,r.1.ledger.toForward,r.1.ledger.seniorOpen,
      r.1.successor.map (fun b => (b.key,b.creditor,b.debtor,b.units)),r.2)

theorem passage :
    (Proper.assess claim ⟨5,1⟩ [⟨.term,7⟩] .alternative ⟨received,7,true⟩
      [fstTransfer,send 3 3 28] cut).1.finished=true ∧
    transferRequired claim received=true ∧
    summary claim none ⟨5,1⟩=some (0,40,60,none,false) ∧
    summary claim none ⟨5,2⟩=some (0,28,48,some (7,30,10,12),false) ∧
    summary claim none=some (0,0,20,some (7,30,10,40),false) ∧
    summary claim (some intent)=some (0,0,20,some (7,30,10,40),true) ∧
    summary claim (some {intent with what:={ask with actingThrough:=none}})=
      some (0,0,20,some (7,30,10,40),true) := by
  repeat' first | apply And.intro | rfl

theorem changes :
    summary claim (some {intent with deal:=9})=summary claim none ∧
    summary claim (some {intent with time:=⟨5,4⟩})=summary claim none ∧
    summary claim (some {intent with time:=⟨5,2⟩})=none ∧
    summary claim (some {intent with uid:=2})=none ∧
    summary claim (some {intent with uid:=2}) ⟨5,1⟩=some (0,40,60,none,true) ∧
    summary {claim with debtorAssent:=true} none=none ∧
    Proper.checkFirst true true [] []=some false ∧
    Proper.checkFirst false true [] []=some true := by
  repeat' first | apply And.intro | rfl
end Dogma.Rank.Series.Movement.Tests
