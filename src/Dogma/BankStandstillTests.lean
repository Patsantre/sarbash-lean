import Dogma.BankStandstillLoss
import Dogma.GuaranteeInactionTests
import Dogma.GuaranteeSuspensionLetterTests



set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Dogma.Guarantee.Pause.Standstill.Tests
open Docket.Advice (Notice)
open Docket.Advice.Example (hearing tell atOnce)
open Inaction (Loss observed)
open Inaction.Trial (x e f t)

def doc := {x with duration := 3, paid := []}
def act := {Inaction.Trial.pause with days := 3}
def bare : Input := ⟨doc,act,[],t⟩
def d := {hearing with file := {hearing.file with duration := 3}}
def address : Input :=
  ⟨{doc with copy := Maturity.Trial.sent Call.prescribed 20, signs := d.invoked},
    act,d.invoked,⟨11,4⟩⟩
def ben := tell d 1 atOnce
def pr := tell d 2 atOnce
def inbox (ns : List Notice) : Mail := ⟨ns,some atOnce,true⟩
def atCut (ns : List Notice) := Docket.Advice.review d address.cut (some atOnce) ns
def toB := order address 1
def toP := order address 2

theorem before_letters :
    address.decision = d ∧ ruling address = some (.yes,100) ∧
    orders {address with cut := ⟨11,2⟩} = [] ∧
    orders {address with act := {act with actual := .no}} = [] ∧
    orders {address with act := {act with orderedBy := 2}} = [] ∧
    orders {address with act := {act with claim := 9}} = [] ∧
    orders {address with cut := atOnce} =
      [.notifyImmediately 3 1 5 8 10 atOnce (some ben.grounds) 3,
       .notifyImmediately 3 2 5 8 10 atOnce (some ben.grounds) 3] ∧
    (evaluate {address with cut := atOnce} (inbox []) []).ordersAndReceipts =
      [(toB,false,some .waiting),(toP,false,some .waiting)] ∧
    (evaluate address (inbox []) []).ordersAndReceipts =
      [(toB,false,some .late),(toP,false,some .late)] ∧
    orders bare = [.notifyImmediately 3 1 5 8 10 atOnce none 3,
                   .notifyImmediately 3 2 5 8 10 atOnce none 3] ∧
    responsibility bare = some [1,2] := by
  repeat' first | apply And.intro | rfl

theorem recipients :
    Docket.assess d.file = some (.yes,100) ∧
    atCut [ben,pr] = some .prompt ∧ atCut [ben,ben] = some .late ∧
    atCut [pr,pr] = some .late ∧ atCut [ben,{pr with days := 2}] = some .late ∧
    atCut [ben,{pr with grounds := pr.grounds.take 1}] = some .late ∧
    atCut [ben,{pr with delivered := some ⟨11,4⟩}] = some .late ∧
    Docket.Advice.review d atOnce none [ben,pr] = some .prompt ∧
    Docket.Advice.review d address.cut none [] = some .unclear ∧ atCut [] = some .late ∧
    atCut [ben,{pr with delivered := none}] = atCut [] ∧
    (evaluate address (inbox [ben,ben]) []).ordersAndReceipts =
      [(toB,true,some .prompt),(toP,false,some .late)] ∧
    (evaluate address (inbox [pr,pr]) []).ordersAndReceipts =
      [(toB,false,some .late),(toP,true,some .prompt)] := by
  repeat' first | apply And.intro | rfl

def inspectP (n : Notice) := performance address (inbox [ben,n]) toP
def later := {pr with delivered := some ⟨11,4⟩}

theorem delivery :
    performance bare (inbox []) (order bare 2) = some .late ∧
    performance bare (inbox [ben]) (order bare 2) = some .late ∧
    performance bare (inbox [pr]) (order bare 2) = some .unclear ∧
    performance bare (inbox [pr]) (order bare 1) = some .late ∧
    inspectP pr = some .prompt ∧ inspectP {pr with grounds := pr.grounds.reverse} = some .prompt ∧
    inspectP {pr with days := 2} = some .late ∧
    inspectP {pr with grounds := pr.grounds.take 1} = some .late ∧
    inspectP {pr with taken := ⟨11,2⟩} = some .late ∧
    inspectP {pr with request := 9} = some .late ∧ inspectP {pr with doc := 4} = some .late ∧
    inspectP {pr with sender := 1} = some .late ∧ inspectP {pr with recipient := 1} = some .late ∧
    inspectP {pr with delivered := none} = some .late ∧
    inspectP later = some .late ∧ received address (inbox [ben,later]) toP = true ∧
    received address (inbox [ben,{pr with delivered := none}]) toP = false ∧
    received address (inbox [ben,{pr with delivered := some ⟨11,5⟩}]) toP = false ∧
    performance address ⟨[later],some ⟨11,4⟩,true⟩ toP = some .prompt ∧
    performance address ⟨[later],none,true⟩ toP = some .unclear ∧
    performance address ⟨[pr],none,false⟩ toP = some .prompt ∧
    performance address ⟨[],some atOnce,false⟩ toP = some .unclear ∧
    performance address (inbox [pr]) {toP with pauseId := 11} = none := by
  repeat' first | apply And.intro | rfl

def b := {e with what := {e.what with full := 9,credit := 2}}
def p := {f with what := {f.what with full := 7,credit := 5}}
def last := {p with time := ⟨14,9⟩}
def next := {p with time := ⟨15,0⟩}
def bill (z : Item Loss) := observed doc act t z

theorem boundary :
    Inaction.taken doc act = true ∧ Docket.assess bare.caseFile = some (.no,100) ∧
    resume bare.span = ⟨15,0⟩ ∧ Maturity.live doc ⟨15,0⟩ = true ∧
    (Maturity.close doc ⟨15,0⟩).map (·.onDemand) = some 100 ∧
    bill last = some [1,2,2] ∧ bill next = none ∧
    exposure bare.people bare.span 2 (some true) 7 5 = .grounds [1,2,2] ∧
    expense bare last = some (.during,[1,2,2]) ∧ expense bare next = some (.later,[1,2,2]) ∧
    expense bare {f with time := ⟨14,9⟩} = some (.during,[1,2,8]) ∧
    expense bare {f with time := ⟨15,0⟩} = some (.later,[1,2,8]) := by
  repeat' first | apply And.intro | rfl


theorem change_link :
    expense bare next = some (.later,[1,2,2]) ∧
    expense bare {next with what := {next.what with causation := some false}} =
      some (.later,[0,0,0]) ∧
    expense bare {next with what := {next.what with causation := none}} =
      some (.later,[2,0,0]) ∧
    expense bare {last with what := {last.what with causation := some false}} =
      some (.during,[0,0,0]) := by
  repeat' first | apply And.intro | rfl

theorem separate_losses :
    Inaction.both doc act t b p = some (some [1,1,7],some [1,2,2]) ∧
    ledger bare [b,next] = some [(31,some (.during,[1,1,7])),(32,some (.later,[1,2,2]))] ∧
    ledger bare [last,next] = none ∧ ledger bare [last,{next with uid := 22}] = none ∧
    ledger bare [b,{next with what := {next.what with incident := b.what.incident}}] = none ∧
    ledger bare [b,{next with uid := b.uid}] = none ∧
    expense bare {next with what := {next.what with byWhom := 3}} = some (.later,[0,0,0]) ∧
    expense bare {next with what := {next.what with byWhom := 1}} = some (.later,[1,1,2]) ∧
    expense bare {next with what := {next.what with credit := 7}} = some (.later,[1,2,0]) ∧
    expense bare {next with what := {next.what with credit := 8}} = none := by
  repeat' first | apply And.intro | rfl


def version (i : Docket.Indication) : Input := ⟨{doc with signs := [i]},act,[i],t⟩
def sound := version Docket.Example.event
def weak := version {Docket.Example.event with reasonable := some false}
def doubtful := version {Docket.Example.event with reasonable := none}
def servedBoth := inbox [tell sound.decision 1 atOnce,tell sound.decision 2 atOnce]

theorem one_history :
    orders sound = orders weak ∧ orders weak = orders doubtful ∧
    (evaluate weak servedBoth [next]).ordersAndReceipts =
      [(order weak 1,true,some .prompt),(order weak 2,true,some .prompt)] ∧
    (evaluate weak servedBoth [next]).liableTo = some [1,2] ∧
    (evaluate weak servedBoth [next]).losses = some [(32,some (.later,[1,2,2]))] ∧
    (evaluate sound (inbox []) [next]).ordersAndReceipts =
      [(order weak 1,false,some .late),(order weak 2,false,some .late)] ∧
    (evaluate sound (inbox []) [next]).liableTo = some [] ∧
    (evaluate sound (inbox []) [next]).losses = some [(32,some (.later,[0,0,0]))] ∧
    ruling sound = some (.yes,100) ∧ ruling weak = some (.no,100) ∧
    ruling doubtful = some (.unknown,100) ∧ responsibility doubtful = none ∧
    expense doubtful next = some (.later,[3,0,0]) ∧
    expense (version {Docket.Example.event with confirmed := some true}) next = expense sound next ∧
    ruling (version {Docket.Example.event with known := ⟨11,4⟩}) = some (.no,100) := by
  repeat' first | apply And.intro | rfl

def incomplete := {weak with act := {act with inventory := .unknown}}
def long := {weak with file := {weak.file with duration := 8}, act := {act with days := 8}}
def releaseAt (m : Moment) := {bare with file := {doc with release := some m}}
def paid (id n : Nat) := {bare with file := {doc with paid := [Ledger.money id 14 3 8 n]}}


theorem challenges :
    orders incomplete = orders weak ∧ ruling incomplete = none ∧ expense incomplete next = none ∧
    (orders long).length = 2 ∧ ruling long = none ∧ expense long next = none ∧
    expense (releaseAt ⟨14,9⟩) last = some (.later,[1,2,2]) ∧
    expense (releaseAt ⟨14,10⟩) last = some (.during,[1,2,2]) ∧
    expense (releaseAt ⟨15,1⟩) next = none ∧
    expense {bare with cut := ⟨14,9⟩} next = none ∧
    expense bare {next with time := ⟨11,2⟩} = none ∧
    expense bare {next with deal := 6} = none ∧
    expense bare {next with what := {next.what with pause := 11}} = none ∧
    expense bare {next with what := {next.what with asset := .money 2}} = none ∧
    expense (paid next.uid 40) next = none ∧ expense (paid act.claim 40) next = none ∧
    expense (paid act.id 40) next = none ∧ expense (paid 17 100) next = none ∧
    expense (paid 17 99) next = some (.later,[1,2,2]) := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Pause.Standstill.Tests
