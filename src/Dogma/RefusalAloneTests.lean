import Dogma.RefusalDecision
import Dogma.OtherActTests
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000

namespace Dogma.PartnerDeal.OtherAct.Response.Tests
open Secondary

def tick (n : Nat) : Moment := ⟨10,n⟩
def art : Title :=
  ⟨{b:=⟨71,19,81,.agreement,22,11,.doAct,.thing 91,1⟩,term:=.on (tick 2)},tick 0,.yes⟩
def act (s : Origin) (live := true) : Cover := ⟨⟨art.b,33,1,tick 1,s,live⟩,none⟩
def call : Call := ⟨51,19,tick 3,⟨22,11,71,1,none⟩⟩
def answer (atStep : Nat) (refusal := 1) (fromWhom := 22) : Answer :=
  ⟨52,19,tick 4,⟨51,fromWhom,11,refusal,some (tick atStep)⟩⟩
def file (x : Option Answer) (s := Origin.regulation) (live := true) : Book :=
  ⟨22,[33],[art],[act s live],[⟨call,x⟩],[],[],.yes⟩
def indiv : Division := ⟨.preserveBoth,⟨false,false,false,.silent,false⟩⟩
def writ : Writ := ⟨53,19,tick 5,⟨71,51,⟨11,33,.doAct,.thing 91,1⟩⟩⟩
def ask (b : Book) (v := Version.citation) := transfer v indiv b writ
def refusal := some (answer 4)
theorem independent :
    prelim .citation .receipt (act .regulation).link (tick 2) (tick 5) (some ⟨call,refusal⟩) = some 1 ∧
    OtherAct.transfer .citation indiv (file refusal) writ=none ∧
    ask (file refusal) = some true ∧ ask (file refusal) .summary = none ∧
    ask (file refusal .contract) = some true ∧
    ask (file refusal .contract) .summary = some true ∧
    ask (file refusal .clause) = some true ∧ ask (file refusal .clause) .summary = none ∧
    ask (file refusal .regulation false) = none ∧ ask (file refusal .contract false) .summary = none := by
  repeat' first | apply And.intro | rfl

theorem dates :
    ask (file none) = none ∧ ask (file (some (answer 4 0))) = none ∧
    ask (file (some (answer 4 1 11))) = none ∧
    ask (file (some (answer 5))) = none ∧ ask (file (some (answer 6))) = none ∧
    transfer .citation indiv (file (some (answer 6))) {writ with time:=tick 7} = some true ∧
    ask {file none with letters:=[⟨{call with what:={call.what with deadline:=some (tick 4)}},none⟩]} = some true ∧
    ask {file none with letters:=[⟨{call with what:={call.what with deadline:=some (tick 5)}},none⟩]} = some false := by
  repeat' first | apply And.intro | rfl

open PartnerDeal.Tests (hand handed mark history request painting)
def undated (h : History) :=
  {h with request:={h.request with what:={h.request.what with deadline:=none}}}
def deliveredBook (h : History) := {Trials.list Trials.additional (handed hand) with letters:=[undated h]}

theorem onceOnly :
    transfer .citation painting (deliveredBook (history PartnerDeal.Tests.art 11 1 1)) request=some false ∧
    transfer .citation painting (deliveredBook {history PartnerDeal.Tests.art 11 1 1 with answer:=none}) request=some false ∧
    transfer .citation painting {deliveredBook (history PartnerDeal.Tests.art 11 1 1) with
      tape:=[hand,hand],marks:=[mark hand,mark hand]} request = none := by
  repeat' first | apply And.intro | rfl

end Dogma.PartnerDeal.OtherAct.Response.Tests
