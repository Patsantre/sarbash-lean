import Dogma.CessionForward
import Dogma.CessionFictionTests
import Dogma.ConveyanceCases
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 30000
namespace Dogma.Cession.Forward.Tests
open Cession.Trials (m deal)
open Mail.Trials (inbox bare)
open Mail.Fiction.Trial (earlier tied later tender)

def d : Pay := ⟨19,17,⟨9,3⟩,⟨7,2,6,.money 1,60⟩⟩
def w : Remit := ⟨m,18,⟨20,17,⟨9,4⟩,⟨7,3,6,.money 1,70⟩⟩⟩
def next (s := w) (x := d) : Later := ⟨some x,some s⟩
def trial (l : List Mail.Letter) (u := next) (e := Evidence.yes) (k := 100) :=
  (audit bare m (deal true true) true (inbox l) (tender bare k) u e).map fun z =>
    (z.initial.credited,z.cash,z.inPerson,z.byForward,z.overDirect,z.overForward,
     z.alreadyPaid,z.balance,z.stillToSend)

theorem histories :
    trial [earlier]=some (0,130,60,40,0,30,0,0,some 30) ∧
    trial [later]=some (100,130,0,0,60,0,70,0,some 30) ∧
    trial [earlier,tied]=trial [earlier] ∧ trial [tied]=none ∧
    trial [earlier] ⟨none,some w⟩=some (0,70,0,70,0,0,0,30,some 30) ∧
    trial [earlier] ⟨some d,none⟩=some (0,60,60,0,0,0,0,40,some 100) ∧
    trial [earlier] ⟨none,none⟩=some (0,0,0,0,0,0,0,100,some 100) ∧
    trial [earlier] next .unknown=some (0,130,60,40,0,30,0,0,none) ∧
    trial [earlier] next .conflict=trial [earlier] next .unknown ∧
    trial [earlier] next .no=some (0,130,60,40,0,30,0,0,some 0) ∧
    trial [later] next .unknown=trial [later] ∧
    trial [later] next .yes 70=some (70,130,30,0,30,0,70,0,some 0) := by
  repeat' first | apply And.intro | rfl

def check (y : Pay) := trial [earlier] (next {w with send:=y})

theorem identification :
    check {w.send with uid:=18}=none ∧ check {w.send with uid:=19}=none ∧
    check {w.send with uid:=m.id}=none ∧ check {w.send with deal:=23}=none ∧
    check {w.send with time:=⟨9,2⟩}=none ∧ check {w.send with time:=⟨9,3⟩}=none ∧
    check {w.send with what:={w.send.what with giver:=2}}=none ∧
    check {w.send with what:={w.send.what with forKey:=8}}=none ∧
    check {w.send with what:={w.send.what with recipient:=4}}=none ∧
    check {w.send with what:={w.send.what with object:=.money 2}}=none ∧
    check {w.send with what:={w.send.what with units:=101}}=none ∧
    trial [earlier] (next {w with source:=19})=none ∧
    trial [earlier] (next {w with move:={m with id:=41}})=none ∧
    trial [earlier] (next w {d with what:={d.what with giver:=3}})=none ∧
    trial [earlier] (next w {d with what:={d.what with recipient:=3}})=none ∧
    trial [earlier] next .yes 69=none ∧ trial [earlier] next .yes 101=none := by
  repeat' first | apply And.intro | rfl

open Bargains.Trials Mail.Archive
theorem archive :
    single 8 [toRow 2 6 60 10 0,remit 3 1 70 11]=some [30,30,70,0,1] ∧
    single 10 [toRow 2 6 60 10 1,remit 3 1 70 11]=some [30,30,70,0,1] ∧
    single 8 [remit 3 1 70 11]=some [30,30,70,30,1] ∧
    single 8 [toRow 2 6 60 10 0]=some [100,100,0,40,1] := by
  repeat' first | apply And.intro | rfl
def afterPayment (n k : Nat) (e : Evidence) :=
  let fw := {w with send:={w.send with what:={w.send.what with units:=k}}}
  (audit bare m (deal true true) true (inbox [earlier]) (tender bare n) ⟨none,some fw⟩ e).map
    fun z => (z.allocation,z.interval,z.stillToSend)

def previous (n k : Nat) :=
  view (ledger 100 [Mail.Trials.letter m 3 8 0] [toRow 1 3 n 9 0,remit 2 1 k 11]) 12 12 []

theorem uncertain :
    afterPayment 1 1 .unknown=some (.unknown,some (0,0),some 0) ∧
    afterPayment 1 1 .no=some (.no,some (0,0),some 0) ∧
    afterPayment 1 1 .yes=some (.yes,some (0,0),some 0) ∧
    afterPayment 1 1 .conflict=some (.conflict,none,none) ∧
    afterPayment 2 1 .unknown=some (.unknown,some (0,1),none) ∧
    afterPayment 2 1 .yes=some (.yes,some (1,1),some 1) ∧
    afterPayment 2 1 .no=some (.no,some (0,0),some 0) ∧
    previous 1 1=some [0,0,1,99,1] ∧ previous 2 1=some [0,1,1,99,0] := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Forward.Tests
