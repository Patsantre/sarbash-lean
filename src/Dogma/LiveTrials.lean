import Dogma.LiveDuty
import Dogma.SeriesTrials
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
namespace Dogma.Repeat.Tests.Live
open Life Life.Ledger Revision Integrated Integrated.Tests Comparison
open Common.Series.Tests

def contract (max : Nat) := tick 2 (.security 2 max false)
def form (n : Nat) (entries : List Event) (cut := 1) : Integrated.Request :=
  let st := oneDay [] []
  let data := {st with through:=some cut,raw:=
    {st.raw with terms:={st.raw.terms with principal:=n},asOf:=cut,events:=tick 1 .opened::entries}}
  recorded ⟨data,early {refund:=some true,surety:=some true},{}⟩
def summary (i : Integrated.Request) (j : EventId) :=
  (Public.obligation i strict j).toOption.map fun q => (q.1.isSome,q.2.1.isSome,q.2.2)
def issued := [contract 1,tick 3 (.agreed .creditorAndIncoming false true),tick 5 (.noticeSent 3 4),
    tick 6 (.coverageDeadline 2 5 1),tick 7 (.noticeReceived 5)]
def agree := tick 9 (.coverageConsent 2 3 3)
def selfN (i : Nat) := tick i (.paid 3 1 3 1)
def next := tick 11 (.paid 4 1 3 1)
def beforeConsent := form 1 (issued++[selfN 8,agree,next])
def afterConsent := form 1 (issued++[agree,selfN 10,next])
def expired := form 1 (issued++[{selfN 8 with day:=2}]) 2

def test (n : Nat) := summary (form 2 [contract n,tick 3 (.paid 4 1 2 1),tick 4 (.paid 2 1 2 1)]) 4
def bare (n : Nat) := summary (form 1 [contract n,tick 3 (.paid 2 1 2 1)]) 3
def views (i : Integrated.Request) (j : EventId) := read i {agenda [11] with discharge:=j}

theorem limits :
    bare 0=some (true,false,.exhausted) ∧
    bare 1=some (true,true,.live 1) ∧
    test 1=some (true,false,.exhausted) ∧
    test 2=some (true,true,.live 1) ∧
    summary (form 1 [tick 2 (.paid 2 1 2 1),tick 3 (.security 2 1 false)]) 2=
      some (false,false,.noDischarge) := by
  repeat' first | apply And.intro | rfl

theorem around :
    summary expired 8=some (true,false,.excluded .noTimelyConsent) ∧
    summary beforeConsent 8=some (true,false,.unresolved .consentOpen) ∧
    summary afterConsent 10=some (true,true,.live 1) ∧
    views beforeConsent 8=some (.error .noDuty) ∧
    views afterConsent 10=some (.ok [([11],[.unchosen],[.refund,.repeatRegress])]) ∧
    (Integrated.evaluate beforeConsent strict).toOption.map
      (fun z => z.answer.review 11 .refund)=some (.alternative ⟨11,.refund,4,1,1,0⟩) := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.Tests.Live
