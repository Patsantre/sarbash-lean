import Dogma.TreasuryIndex
import Dogma.TreasuryRecordTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
namespace Dogma.Edict.Treasury.Record.Index.Tests
open Record.Tests (a d p contested ok unclear test)
open Export (day)
open Treasury.Tests (receipt)
def court (k : Person) := test .judgment a {d with authority:=k} (some {p with court:=k})
def official : Register := ⟨.yes,[entry a],[receipt 82 2]⟩
def switch (k : Key) : Claim :=
  {a with caseFile:={a.caseFile with events:={a.caseFile.events with
    g:={contested with id:=k},liftedBy:={endOf a with order:=k}}},cost:={a.cost with obligation:=k}}
def decision (b : Claim) := {d with act:=orderOf b,lifting:=endOf b}
def petition (b : Claim) := some {p with act:=orderOf b}
def ask (r : Register) (b : Claim) :=
  linked r .judgment b (decision b) (petition b) (day 20) .yes .yes
theorem roles :
    court 92=ok ∧ court 81=unclear ∧ court 82=unclear ∧ court 3=unclear ∧ court 4=unclear := by
  repeat' first | apply And.intro | rfl

theorem second :
    ask official a=ok ∧ switch 40=a ∧
    test .judgment (switch 41) (decision (switch 41)) (petition (switch 41))=ok ∧
    ask official (switch 41)=unclear ∧
    ask {official with losses:=[entry a,entry (switch 41)]} a=unclear ∧
    ask {official with losses:=[entry a,entry (switch 41)]} (switch 41)=unclear ∧
    ask {official with losses:=[entry a,entry a]} a=unclear ∧
    ask {official with losses:=[entry {a with cost:={a.cost with id:=26}},entry a]} a=ok ∧
    ask {official with complete:=.unknown} a=unclear ∧
    ask official {a with cost:={a.cost with units:=8}}=unclear ∧
    ask {official with money:=[receipt 82 6]} a=(true,some 6,some [(true,true,some 0)]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Edict.Treasury.Record.Index.Tests
