import Dogma.InsolventCut
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Plural.ShareBack.Fraction.Insolvent.Trial
open Pair (wire)
open ShareBack.Trials (paid)
open Fraction.Tests (sample)
def entry : Windup.Entry := ⟨81,12,⟨2,6⟩,.liquidation,.yes,⟨2,7⟩,.unknown⟩
def book (es : List Passive.Step) : Case :=
  ⟨{sample with t:=⟨2,2⟩,steps:=paid++es},12,⟨2,3⟩,.yes,81,entry,.yes,.yes,.yes⟩
def endAt : Moment := ⟨2,8⟩
def atEnd (d : Case) := finish d endAt endAt
def read (es : List Passive.Step) := atEnd (book es)

theorem result :
    read []=some ⟨400,0,400⟩ ∧
    read [wire 4 12 10 100]=some ⟨400,100,300⟩ ∧
    read [wire 4 12 10 40,wire 5 12 10 60]=some ⟨400,100,300⟩ ∧
    read [wire 4 12 10 400]=some ⟨400,400,0⟩ ∧ read [wire 4 12 10 401]=none ∧
    read [wire 6 12 10 1]=none ∧ read [wire 7 12 10 1]=none ∧
    read [wire 9 12 10 1]=read [] ∧
    read [wire 4 11 10 100]=read [] ∧ read [wire 4 12 20 100]=read [] ∧
    read [wire 4 12 11 100]=read [] ∧
    read [{wire 4 12 10 100 with deal:=18}]=read [] ∧
    read [{wire 4 12 10 100 with what:={ (wire 4 12 10 100).what with which:=8}}]=read [] ∧
    read [wire 4 12 10 40,wire 4 12 10 60]=none ∧
    read [wire 4 12 10 40,{wire 5 12 10 60 with uid:=(wire 4 12 10 40).uid}]=none := by
  repeat' first | apply And.intro | rfl

theorem procedure :
    finish (book []) ⟨2,5⟩ endAt=none ∧
    finish (book []) ⟨2,6⟩ ⟨2,6⟩=none ∧
    finish (book []) ⟨2,6⟩ ⟨2,7⟩=some ⟨400,0,400⟩ ∧
    atEnd {book [] with endRecord:={entry with kind:=.starting}}=none ∧
    atEnd {book [] with endRecord:={entry with kind:=.removal,ordinary:=.yes}}=none ∧
    atEnd {book [] with endRecord:={entry with entity:=11}}=none ∧
    atEnd {book [] with openFor:=11}=none ∧ atEnd {book [] with registry:=82}=none ∧
    atEnd {book [] with endRecord:={entry with proof:=.conflict}}=none ∧
    atEnd {book [] with noSpecial:=.no}=none ∧ atEnd {book [] with fullLedger:=.unknown}=none ∧
    atEnd {book [] with noOtherTerms:=.unknown}=none ∧ atEnd {book [] with bankruptcy:=.unknown}=none ∧
    atEnd {book [] with openAt:=⟨2,6⟩}=none ∧ atEnd {book [] with openAt:=⟨2,1⟩}=none ∧
    atEnd {book [] with origin:={sample with steps:=[wire 1 10 20 1000,wire 2 11 20 200],t:=⟨2,2⟩}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.ShareBack.Fraction.Insolvent.Trial
