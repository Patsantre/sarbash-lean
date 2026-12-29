import Dogma.PluralOneTerms
import Dogma.PluralRoutesTests
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
namespace Dogma.Plural.External.Schedule.Expense.Tests
open Active Active.Trials External.Tests ShareBack Contract

def tri (n := 12) (s := 1) :=
  let c := sides n true true s
  let f := file c
  let b := {group c with file:={f with group:={f.group with payers:=⟨10,[11,12]⟩}}}
  {c with atDebt:={c.atDebt with debt:=b}}
def split (last:=7) (who:=10) (c:=tri 12) : Request :=
  ⟨hist c [wire 3 20 5 10 2,wire 4 21 last 10 4 who],10,20,.yes,.yes,[],[]⟩

def r := split 7
def second := split 7 11
def larger := split 9
def scaled := split 9 10 (tri 7 2)

theorem shares :
    balance r.x 12 21=some 0 ∧
    watch r.x 12 21 (Portion.receiver 20)=some 5 ∧
    watch r.x 12 21 (Portion.receiver 21)=some 7 ∧
    creditedAll r=some 12 ∧ alone r=true ∧
    initial r 10=none ∧ initial r 11=some ⟨12,3⟩ ∧ initial r 12=some ⟨12,3⟩ ∧
    initial r 21=none ∧ initial {r with holder:=21} 11=initial r 11 ∧
    initial {r with holder:=22} 11=none ∧
    initial {r with payer:=11} 12=none ∧
    initial larger 11=some ⟨12,3⟩ ∧ creditedAll larger=some 12 ∧
    initial scaled 11=some ⟨7,3⟩ ∧ creditedAll scaled=some 14 ∧
    initial (split 6) 11=none ∧
    balance second.x 12 21=some 0 ∧ creditedAll second=some 5 ∧
    initial second 11=none ∧ initial {second with payer:=11} 12=none ∧
    initial {r with expense:=.unknown} 11=none ∧ initial {r with full:=.unknown} 11=none ∧
    initial {r with x:={r.x with complete:=.unknown}} 11=none ∧
    initial {r with x:={r.x with cash:=r.x.cash++r.x.cash}} 11=none := by
  repeat' first | apply And.intro | rfl

def terms (day : Nat) (p:=10) : Deed :=
  ⟨duty r,p,⟨day,1⟩,.price [(12,0),(11,8),(10,4)]⟩
def sign (d : Deed) (ps : List Person:=[11,12,10]) := ps.map fun p => Acceptance.mk p d.startAt d
def agree (d : Deed) (ps : List Person:=[11,12,10]) := {r with signatures:=sign d ps}
def early := terms 9
def late := terms 10
def future := terms 11
def actual := {late with startAt:=⟨10,5⟩}
def service := {actual with terms:=.personal [(11,.work 77),(12,.give 43)]}
def conflicting := {actual with duty:={duty r with face:=13}}
def prior := Passive.Trials.act 8 (.paid 12 10 (.money 1) 1)

theorem agreement :
    special (agree early) early=some (.costs [(11,8),(12,0)]) ∧
    special (agree actual) actual=some (.costs [(11,8),(12,0)]) ∧
    special (agree service) service=some (.duties [(11,.work 77),(12,.give 43)]) ∧
    initial (agree actual) 11=none ∧
    special (agree actual [10,11,20]) actual=none ∧ initial (agree actual [10,11,20]) 11=some ⟨12,3⟩ ∧
    initial (agree future) 11=some ⟨12,3⟩ ∧ special (agree future) future=none ∧
    initial (agree (terms 9 12)) 11=some ⟨12,3⟩ ∧
    initial (agree conflicting) 11=none ∧ special (agree conflicting) conflicting=none ∧
    special {r with signatures:=sign actual++sign early} actual=none ∧
    special {r with signatures:=sign actual++sign actual} actual=some (.costs [(11,8),(12,0)]) ∧
    initial {r with internal:=[prior]} 11=none ∧
    special {(agree service) with internal:=[prior]} service=none ∧
    balance (agree actual).x 11 21=some 0 := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.External.Schedule.Expense.Tests
