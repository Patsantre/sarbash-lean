import Dogma.InsideShare
import Dogma.PluralPayoutTests


set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 22000
namespace Dogma.Plural.InsideShare.Tests
open External External.Schedule ShareBack Contract
open External.Schedule.Expense (Request duty)
open Payout.Tests (solo crossed cut withCash)
open Active.Trials (wire)



def joint : Request := withCash solo crossed.x.cash
def paper (t : Nat) (ds : Table) (share := true) : Edition :=
  ⟨⟨duty joint,10,⟨10,t⟩,.price ds⟩,share,none⟩
def base := paper 1 [(12,4),(10,4),(11,4)]
def change := paper 6 [(10,2),(11,8),(12,2)]
def amendment := {change with replaces:=some base.deed}
def single := paper 1 [(11,8),(12,0),(10,4)] false
def vote (e : Edition) (p : Person) (yes := true) : Voice :=
  ⟨e,p,e.deed.startAt,yes⟩
def votes (e : Edition) (ps : List Person := [12,10,11]) :=
  ps.map fun p => vote e p
def equal : Sheet := ⟨11,12,⟨5,7,0⟩,⟨4,4,4⟩,⟨0,0,0,0,1,3⟩⟩
def special : Sheet := ⟨11,12,⟨5,7,0⟩,⟨2,8,2⟩,⟨0,0,1,0,2,0⟩⟩
def alone : Sheet := ⟨11,12,⟨12,0,0⟩,⟨4,8,0⟩,⟨0,0,8,0,0,0⟩⟩

theorem fiveSeven :
    Payout.ledger joint=some ⟨5,5,7,0⟩ ∧
    watch joint.x 12 20 (Portion.receiver 20)=some 5 ∧
    watch joint.x 12 21 (Portion.receiver 21)=some 7 ∧
    conclude joint (votes base)=some (base,equal) ∧
    conclude joint (votes change)=some (change,special) ∧
    conclude joint (votes single)=none ∧
    conclude solo (votes base)=none ∧
    conclude solo (votes single)=some (single,alone) ∧
    conclude crossed (votes change)=some (change,special) ∧
    conclude Payout.Tests.divided (votes single)=some (single,alone) ∧
    Payout.award joint=none ∧ Payout.award {joint with payer:=11}=none ∧
    Payout.claim solo 10=none ∧ (Payout.claim solo 11).bind Ratio.integer=some 4 ∧
    (Payout.claim solo 12).bind Ratio.integer=some 4 := by
  repeat' first | apply And.intro | rfl

theorem witnesses :
    Solution joint (votes base) base equal ∧
    Solution joint (votes change) change special ∧
    Solution solo (votes single) single alone :=
  ⟨(conclude_iff ..).mp rfl,(conclude_iff ..).mp rfl,(conclude_iff ..).mp rfl⟩

theorem positions :
    equal.shares=⟨4,4,4⟩ ∧ equal.pay.gets=⟨1,3,0⟩ ∧ equal.pay.gives=⟨0,0,4⟩ ∧
    special.shares=⟨2,8,2⟩ ∧ special.pay.gets=⟨3,0,0⟩ ∧
    special.pay.gives=⟨0,1,2⟩ ∧ alone.pay.gets.a=8 ∧ alone.shares.a=4 ∧
    ¬Direct equal.paid equal.shares ⟨0,0,0,0,4,4⟩ ∧
    ¬Direct equal.paid equal.shares ⟨1,0,1,0,1,3⟩ := by
  simp [equal,special,alone,Direct,Balanced,Transfers.gives,Transfers.gets]

theorem time :
    allocation (cut joint 0) (votes base) base=none ∧
    allocation (cut joint 1) (votes base) base=some ⟨4,4,4⟩ ∧
    conclude (cut joint 1) (votes base)=none ∧
    inspect (cut joint 3) (votes base) 12 21 7=
      ((some ⟨5,5,0,7⟩,some 7,some true),none) ∧
    Schedule.ask (cut joint 3).x 12 21 8=some false ∧
    conclude (cut joint 4) (votes base)=some (base,equal) ∧
    conclude (cut joint 5) (votes change)=none ∧
    conclude (cut joint 6) (votes change)=some (change,special) ∧
    inspect (cut joint 6) (votes change) 12 20 1=
      ((some ⟨5,5,7,0⟩,some 0,some false),some (change,special)) ∧
    Schedule.ask (cut joint 6).x 11 21 1=some false := by
  repeat' first | apply And.intro | rfl

def atPos (e : Edition) (p pos : Nat) : Voice := {vote e p with stamp:=⟨10,pos⟩}
def early := [atPos change 10 1,atPos change 11 2,atPos change 12 3]

theorem signatures :
    accepted (cut joint 5) early change=false ∧
    accepted (cut joint 6) early change=true ∧
    conclude (cut joint 6) early=some (change,special) ∧
    conclude joint (atPos change 12 6 :: votes change [10,11])=some (change,special) ∧
    conclude joint (atPos change 12 7 :: votes change [10,11])=none ∧
    conclude joint (votes change [10,11,11])=none ∧
    conclude joint (votes change [11,12,20])=none ∧
    conclude joint (votes change [10,12,21])=none ∧
    conclude joint (votes change [10,11,20,21])=none ∧
    conclude joint (vote change 12 false :: votes change [10,11])=none ∧
    conclude solo (votes single [10,11,20])=none ∧
    conclude joint (vote change 20 false :: votes change)=some (change,special) ∧
    conclude joint (vote change 21 true :: votes change)=some (change,special) ∧
    conclude joint (votes change [21,11,10,12,12])=some (change,special) ∧
    conclude solo (vote single 20 false :: votes single)=some (single,alone) := by
  repeat' first | apply And.intro | rfl

def both := votes base ++ votes amendment
def alternative := paper 6 [(12,2),(10,2),(11,8)]
def sameMoment := paper 4 [(10,2),(11,8),(12,2)]



theorem versions :
    conclude (cut joint 4) (votes sameMoment)=some (sameMoment,special) ∧
    conclude (cut joint 5) both=some (base,equal) ∧
    conclude (cut joint 6) both=some (amendment,special) ∧
    conclude joint (votes amendment ++ votes base)=some (amendment,special) ∧
    calculate joint both base=none ∧ allocation joint both base=none ∧
    conclude joint (votes amendment)=none ∧
    conclude joint (votes change ++ votes base)=none ∧
    conclude joint (votes base ++ votes change)=none ∧
    conclude joint (votes base ++ votes amendment [10,11])=some (base,equal) ∧
    conclude joint (votes base [12] ++ votes change [10,11])=none ∧
    conclude joint (votes base ++ votes amendment [10,11] ++ [vote change 12])=some (base,equal) ∧
    conclude joint (votes change [10,11] ++ [vote alternative 12])=none ∧
    conclude joint (votes alternative)=some (alternative,special) ∧
    conclude joint (votes change ++ votes change)=some (change,special) := by
  repeat' first | apply And.intro | rfl

def wrong := paper 1 [(10,4),(12,4),(11,5)]
def duplicate := paper 1 [(10,4),(11,4),(11,4)]
def outsider := paper 1 [(10,4),(11,4),(20,4)]
def otherKey := {base with deed:={base.deed with duty:={duty joint with key:=8}}}
def twoNames := paper 1 [(10,6),(11,6)]
def different := {base with deed:={base.deed with payer:=12}}
def otherMode := {base with shared:=false}

theorem changedFacts :
    accepted joint (votes wrong) wrong=true ∧ allocation joint (votes wrong) wrong=none ∧
    conclude joint (votes wrong)=none ∧ conclude joint (votes duplicate)=none ∧
    conclude joint (votes outsider)=none ∧ conclude joint (votes twoNames)=none ∧
    conclude joint (votes otherKey)=none ∧ conclude joint (votes different)=none ∧
    conclude joint (votes base [10,11] ++ votes otherMode [12])=none ∧
    conclude {joint with expense:=.unknown} (votes base)=none ∧
    conclude {joint with full:=.unknown} (votes base)=none ∧
    conclude {joint with x:={joint.x with complete:=.unknown}} (votes base)=none ∧
    conclude {joint with holder:=21} (votes base)=some (base,equal) ∧
    conclude {joint with holder:=22} (votes base)=none := by
  repeat' first | apply And.intro | rfl

def extra := wire 33 21 7 10 5 11
def withExtra := withCash joint (joint.x.cash ++ [extra])
def badId := withCash joint (joint.x.cash ++ [{extra with uid:=31}])
def misdirected := withCash crossed [Payout.Tests.first,wire 32 20 7 10 4 11]
def back : Passive.Step := ⟨71,17,⟨10,5⟩,⟨7,.paid 12 10 (.money 1) 1⟩⟩
def paidInside := {joint with internal:=[back]}

theorem double :
    Payout.ledger badId=none ∧ conclude badId (votes base)=none ∧
    Payout.sent {withExtra with payer:=11}=14 ∧
    Payout.ledger {withExtra with payer:=11}=some ⟨14,7,5,0⟩ ∧
    conclude withExtra (votes base)=some (base,equal) ∧
    Schedule.balance misdirected.x 10 21=some 7 ∧
    conclude misdirected (votes base)=none ∧
    conclude (withCash joint misdirected.x.cash) (votes base)=some (base,equal) ∧
    conclude (cut paidInside 4) both=some (base,equal) ∧
    conclude (cut paidInside 5) both=none ∧
    allocation (cut paidInside 6) both amendment=some special.shares ∧
    conclude (cut paidInside 6) both=none ∧
    Schedule.balance paidInside.x 11 21=some 0 ∧
    conclude {joint with internal:=[{back with deal:=18}]} (votes base)=some (base,equal) ∧
    conclude {joint with internal:=[Payout.Bridge.row Payout.Tests.first]} (votes base)=none ∧
    conclude {joint with internal:=[{back with what:=⟨7,.paid 12 10 (.work 9) 1⟩}]} (votes base)=none := by
  repeat' first | apply And.intro | rfl


def signedSolo := {solo with signatures:=Expense.Tests.sign single.deed}
def old : Request := Payout.Tests.withCash Payout.Tests.pair
  [wire 3 1 5 1 3 2,wire 4 1 7 1 4 3]
def pact : Accord := ⟨7,17,⟨1,1⟩,2,true,.price [(2,6),(3,6)]⟩
def pairRun (r : Request) (p q : Person) (a : Accord) :=
  let b := Payout.Bridge.entry r
  Pair.agree b.b p q b.steps r.x.asOf a true
def nilThird := paper 1 [(10,6),(11,6),(12,0)]

theorem compare :
    conclude signedSolo []=some (single,alone) ∧
    Payout.award signedSolo=some (.agreed single.deed (.costs [(11,8),(12,0)])) ∧
    Payout.claim signedSolo 11=none ∧
    pairRun old 2 3 pact=some ⟨1,0⟩ ∧
    pairRun joint 10 11 (accord nilThird.deed (Expense.Tests.sign nilThird.deed))=none ∧
    conclude joint (votes nilThird [10,11])=none ∧
    conclude joint (votes nilThird)=some (nilThird,⟨11,12,⟨5,7,0⟩,⟨6,6,0⟩,two ⟨1,0⟩⟩) := by
  repeat' first | apply And.intro | rfl

def otherPayer := {change with deed:={change.deed with payer:=11}}
def rival := votes base ++ votes otherPayer


theorem conflictingPayers :
    conclude {joint with payer:=11} (votes otherPayer)=some
      (otherPayer,⟨10,12,⟨7,5,0⟩,⟨8,2,2⟩,⟨1,0,0,0,0,2⟩⟩) ∧
    conclude joint rival=none ∧ conclude {joint with payer:=11} rival=none := by
  exact ⟨rfl,rfl,rfl⟩

def postponed (e : Edition) := {e with deed:={e.deed with startAt:=⟨10,6⟩}}


theorem earlierLater :
    conclude (cut joint 4) (votes (postponed base))=none ∧
    conclude (cut joint 6) (votes (postponed base))=some (postponed base,equal) ∧
    conclude (cut solo 4) (votes single)=some (single,alone) ∧
    conclude (cut solo 4) (votes (postponed single))=none ∧
    conclude (cut solo 6) (votes (postponed single))=some (postponed single,alone) ∧
    conclude solo (votes single [10,11] ++ [vote (postponed single) 12])=none ∧
    Payout.claim (forSingle solo (votes single) single) 11=none ∧
    Payout.award (forSingle solo (votes single) single)=
      some (.agreed single.deed (.costs [(11,8),(12,0)])) := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.InsideShare.Tests
