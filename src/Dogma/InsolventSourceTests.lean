import Dogma.InsolventSource
import Dogma.InsolventCutTests
import Dogma.FailedDebtorTests
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Plural.ShareBack.Fraction.Insolvent.Source.Trial
open Pair (wire)
open Insolvent.Trial (book endAt)

def base (es : List Passive.Step) : Case := {book es with openAt:=⟨2,4⟩}
def sample := base [wire 3 12 10 60,wire 5 12 10 12]
def proof (n : Nat) : Proof :=
  ⟨81,slip sample.origin endAt sample.openFor (wire 5 12 10 n),⟨2,7⟩,.yes⟩
def check (ps : List Proof) := separate sample endAt endAt ps
def stat (v : Option Nat) : Option Statement := some ⟨⟨400,72,328⟩,60,12,v⟩

theorem attribution :
    check []=stat none ∧
    check [proof 12]=stat (some 12) ∧
    check [proof 12,proof 12]=stat (some 12) ∧
    check [{proof 12 with estate:=.no}]=stat (some 0) ∧
    check [{proof 12 with estate:=.unknown}]=stat none ∧
    check [proof 12,{proof 12 with estate:=.no}]=stat none ∧
    check [proof 13]=stat none ∧
    check [proof 12,proof 13]=stat none ∧
    check [{proof 12 with registry:=82}]=stat none ∧
    check [{proof 12 with known:=⟨2,4⟩}]=stat none ∧
    check [{proof 12 with known:=⟨2,9⟩}]=stat none ∧
    check [proof 12,{proof 12 with known:=⟨2,9⟩,estate:=.no}]=stat (some 12) := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    separate (base []) endAt endAt []=some ⟨⟨400,0,400⟩,0,0,some 0⟩ ∧
    separate (base [wire 3 12 10 72]) endAt endAt []=some ⟨⟨400,72,328⟩,72,0,some 0⟩ ∧
    separate (base [wire 4 12 10 72]) endAt endAt []=none ∧
    finish (base [wire 4 12 10 72]) endAt endAt=some ⟨400,72,328⟩ ∧
    separate (base [wire 5 12 10 72]) endAt endAt []=some ⟨⟨400,72,328⟩,0,72,none⟩ ∧
    finish (base [wire 6 12 10 72]) endAt endAt=none ∧
    ShareBack.Trials.projected [wire 6 12 10 72]=some (400,328,164,564,⟨0,564,0⟩) := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.ShareBack.Fraction.Insolvent.Source.Trial
