import Dogma.AgencyOneClock
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Dogma.Redress.Release.Postings.PairTests
open Trials Postings.Tests Worth Worth.Tests Agency.Ledger
open Sign.Tests (pos)

def withEarlier (p : Recipient.Capacity) : EvidenceBook :=
  let a := two 0 p
  ⟨{a.fine with paths:=⟨wire 100 12 11 3,[]⟩::a.fine.paths},
   {a.loss with paths:=⟨wire 101 13 12 6,[]⟩::a.loss.paths}⟩
def broken : EvidenceBook :=
  let a := two 0
  {a with loss:={a.loss with paths:=[⟨held (wire 2 15 12 6),[{sent with time:=⟨13,1⟩}]⟩]}}

def check (a : EvidenceBook) (d:=14) (n:=8) := ask a .both .distinct sample ⟨d,n⟩
def sale (a : EvidenceBook) (n : Nat) := resultOf a .both .distinct prior (pos n)

theorem asOfDate :
    check (two 0)=.no ∧ check (two 0 .valid)=.no ∧
    check (withEarlier .valid)=.yes ∧ check (withEarlier .none)=.yes ∧
    check (withEarlier .valid) 15 0=.conflict ∧ check (withEarlier .none) 15 0=.conflict ∧
    check broken=.conflict ∧ check broken 12=.no ∧
    sale (extended 7) 6=some (0,(3,6),[(false,true)]) ∧
    sale (extended 7 .valid) 6=some (0,(3,6),[(false,true)]) ∧
    sale (extended 7) 7=none ∧ sale (extended 7 .valid) 7=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Postings.PairTests
