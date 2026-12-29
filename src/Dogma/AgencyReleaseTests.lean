import Dogma.AgencyWorth
import Dogma.ReleaseTests
import Dogma.RecoveryCourtTests
set_option autoImplicit false
set_option maxHeartbeats 6600000
namespace Dogma.Redress.Release.Postings.Tests
open Trials Agency.Ledger

def held (e : Pay) := {e with what:={e.what with recipient:=67}}
def evidence (b : Bond) (xs : List Leg) (power := Recipient.Capacity.valid) : Money :=
  ⟨⟨b,[⟨67,b.creditor,b.key,b.deal,power⟩],[],false⟩,xs⟩
def onBehalf (x : File) (p q : Pay) (power := Recipient.Capacity.valid)
    (forward : List Pay := []) : EvidenceBook :=
  ⟨evidence (charge x) [⟨held p,[]⟩],
    evidence (loss x) [⟨held q,forward⟩] power⟩

def d (p q : Nat) (power := Recipient.Capacity.valid) (xs : List Pay := []) :=
  onBehalf sample (wire 1 15 11 p) (wire 2 18 12 q) power xs

def ask (a : EvidenceBook) (r := Reading.both) (direction:=Direction.distinct)
    (x:=sample) (t:=endDay) := decision .author x a t r direction
def sent (n:=6) : Pay := ⟨55,4,⟨19,1⟩,⟨2,67,3,.money 1,n⟩⟩

theorem branches :
    ask (d 3 6)=.yes ∧ ask (d 3 6) .economic=.yes ∧ ask (d 3 6) .paymentOfEach=.yes ∧
    ask (d 3 6 .forged)=.no ∧ ask (d 3 6 (.revoked false false true))=.yes ∧
    ask (d 3 6 .none [sent])=.yes ∧ ask (d 3 6 .none [sent 5])=.no ∧
    ask (d 3 6 .none [sent]) .both .distinct sample ⟨19,0⟩=.no ∧
    ask (d 3 6 .none [sent]) .both .distinct sample ⟨19,1⟩=.yes ∧
    ask (d 4 5)=.no ∧ ask (d 4 5) .both .joined=.yes ∧
    ask (d 1 6) .both=.no ∧ ask (d 1 6) .economic=.yes ∧
    ask (d 3 6) .both .distinct {sample with coverage:=.unknown}=.unknown ∧
    ask (d 3 6) .both .distinct {sample with arrangement:=.keep}=.no ∧
    ask (d 3 6) .both .distinct {sample with separateLoss:=5}=.conflict ∧
    ask (d 3 6 .none [{sent with uid:=1}])=.conflict ∧
    ask (onBehalf sample (wire 1 10 11 3) (wire 2 18 12 6))=.conflict := by
  repeat' first | apply And.intro | rfl

open Worth Worth.Tests Worth.Forwarded
open Sign.Tests (pos)
def prior := [price,back 100]
def paper := file c prior (pos 9)
def kit (p n : Nat) (q := Recipient.Capacity.valid) (xs : List Pay:=[]) :=
  onBehalf paper (fine p 7) (repay n) q xs
def resultOf (a : EvidenceBook) (r:=Reading.both) (v:=Direction.distinct)
    (ys:=prior) (t:=pos 9) :=
  (Worth.Forwarded.assess c .author ys a t r v).map fun z =>
    (z.applied,z.left,z.results.map fun o => (o.covered,o.canAsk))
def after := some (6,(0,0),[(true,false)])
def throughAgent : Pay := ⟨37,7,pos 8,⟨14,67,1,.money 1,6⟩⟩
theorem goodsClaim :
    resultOf (kit 3 6)=after ∧ resultOf (kit 3 6 .none [throughAgent])=after ∧
    resultOf (kit 3 6 .none [throughAgent]) .both .distinct prior (pos 7)=
      some (0,(0,6),[(false,true)]) ∧
    resultOf (kit 4 5)=some (5,(0,1),[(false,true)]) ∧
    resultOf (kit 4 5) .both .joined=after ∧
    resultOf (kit 1 6) .both=some (6,(2,0),[(false,true)]) ∧
    resultOf (kit 1 6) .economic=some (6,(2,0),[(true,false)]) ∧
    resultOf (kit 3 6) .both .distinct [price]=none ∧
    resultOf (kit 3 6) .both .distinct [price,back 100,repay 6]=none ∧
    resultOf (kit 3 6) .both .distinct [{price with uid:=14},back 100]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Release.Postings.Tests
