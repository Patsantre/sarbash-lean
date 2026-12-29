import Dogma.PactReservationBooks
import Dogma.PrincipalPactTrials



set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
namespace Dogma.Guarantee.Revision.Pact.Reservation.Tests
open Reserved Books

def base : Undertaking := {bank with quantity := .fixed 120}
def amountRule := Relay.reserved
def free : Rule := {Reserved.Trial.rev with withAssent := false}
def book (rules : List Rule) (who := 2) : Issue :=
  let d := {Relay.Tests.relay.d with text := base, step := Sent.send .handedOver who}
  let b : Docket := ⟨d,.paper,rules,[]⟩
  let c := Reserved.paper b
  let leg := {Relay.Tests.leg with copy := c}
  ⟨⟨d,.paper,some 3,c,[Issuance.sealed c],.yes,if who = 2 then some leg else none⟩,
    .writing,120,[9]⟩
def mixed := book [amountRule,free]
def ask (x : Issue) (e : Edit) := Reserved.Trial.ask x.book e

def old : Conditions := ⟨90,7,11⟩
def proposed : Conditions := ⟨95,9,3⟩
def endDay : Moment := ⟨15,2⟩
def file (x : Issue) (e : Edit) (b : Nat) (before := old) (after := proposed) :
    History Conditions :=
  let p := ask x e
  ⟨x,⟨base,40,⟨p,17⟩,41,before,after⟩,some ⟨p,true,{letter with received := ⟨14,b⟩}⟩,
    ⟨[],.complete⟩⟩
def history (n : Nat) (b := 5) := file mixed (.set n) b
def signed (x : History Conditions) (i : Nat) : Signed Subject Conditions :=
  ⟨x.offer,2,3,⟨14,i⟩,true,true⟩
def attach (x : History Conditions) (s : Signed Subject Conditions) :=
  {x with docs := ⟨[s],.complete⟩}
def consent (x : History Conditions) (i := 6) := attach x (signed x i)
def expected (n b : Nat) (i : Option Conditions) :=
  some (Edit.set n,Moment.mk 14 b,i)
def flows (m : Nat) : Frame :=
  ⟨17,1,{Pact.Trial.sent m with time := ⟨14,7⟩},
    [{Pact.Trial.repaid with time := ⟨14,8⟩},Pact.Trial.rent,Pact.Trial.counter]⟩

theorem bothSigns :
    Two mixed amountRule free ∧
    resolve (history 80) ⟨14,4⟩ .words = none ∧
    resolve (history 80) ⟨14,5⟩ .words = expected 80 5 (some old) ∧
    resolve (history 160) ⟨14,5⟩ .words = expected 160 5 (some old) ∧
    resolve (history 80) endDay .purpose = expected 80 5 (some old) ∧
    resolve (history 160) endDay .purpose = expected 160 5 (some old) ∧
    resolve (file {mixed with old := 119} (.set 80) 5) endDay .words = none ∧
    resolve {history 80 with reply := (history 81).reply} endDay .words = none := by
  refine ⟨⟨Or.inl rfl,rfl,rfl,rfl⟩,?_⟩
  repeat' first | apply And.intro | rfl

theorem ledgerEdges :
    statement (history 80) (flows 79) endDay .words = some (⟨79,1,0⟩,some ⟨79,69,5,10⟩) ∧
    statement (history 160) (flows 79) endDay .words = some (⟨79,81,0⟩,some ⟨79,69,5,10⟩) ∧
    statement (history 80) (flows 80) endDay .words = some (⟨80,0,0⟩,some ⟨80,70,5,10⟩) ∧
    statement (history 80) (flows 81) endDay .words = none ∧
    statement (history 160) (flows 96) endDay .words = some (⟨96,64,0⟩,some ⟨96,80,5,10⟩) ∧
    statement (consent (history 160)) (flows 96) endDay .words =
      some (⟨96,64,0⟩,some ⟨96,85,7,2⟩) ∧
    statement (history 80 7) (flows 79) endDay .words = none ∧
    statement (history 80) {flows 79 with currency := 2} endDay .words = none := by
  repeat' first | apply And.intro | rfl



def both := book [amountRule,Reserved.Trial.rev]
def earlierPacket (x : Issue) (n : Nat) : Rider.Packet Conditions :=
  let p := ask x (.set n)
  ⟨x.book,x.form,x.old,x.events,Reserved.Trial.reply p,
    ⟨base,40,p,41,old,proposed⟩,⟨[],.complete⟩⟩

def earlierFile (x : Issue) (n : Nat) : Pact.File Conditions :=
  let a : Redraft.Amendment := ⟨Relay.edition x.trail,6,{withdrawal with action := .set n},
    .replacement (Redraft.changeSum base n)⟩
  ⟨x.trail,x.old,x.events,⟨a,letter⟩,⟨base,40,a,41,old,proposed⟩,⟨[],.complete⟩⟩

theorem amountGap :
    Relay.path mixed.trail = .viaPrincipal ∧
    Relay.legs mixed.trail ⟨13,2⟩ = true ∧
    Certificate.examine mixed.trail.copy 3 mixed.trail.certify .yes = .accepted ∧
    Relay.delivered mixed.trail ⟨13,2⟩ = false ∧
    Pact.run (earlierFile mixed 80) endDay .words = none ∧
    covers 120 free.scope (.set 80) = false ∧
    allowed mixed (ask mixed (.set 80)) [Reserved.Trial.reply (ask mixed (.set 80))] endDay = true ∧
    Rider.inside (earlierPacket both 80) endDay = some old ∧
    Rider.inside (earlierPacket mixed 80) endDay = none ∧
    Rider.inside (earlierPacket mixed 160) endDay = none ∧
    resolve (history 80 2) endDay .words = expected 80 2 (some old) ∧
    resolve (history 160 2) endDay .words = expected 160 2 (some old) := by
  repeat' first | apply And.intro | rfl



theorem oneClause :
    revoke mixed (ask mixed .cancel) endDay = true ∧
    revoke both (ask both .cancel) endDay = false ∧
    allowed mixed (ask mixed (.set 80)) [] endDay = false ∧
    allowed mixed (ask mixed (.set 160)) [] endDay = false ∧
    resolve (file both (.set 80) 2) endDay .words = expected 80 2 (some old) ∧
    resolve (file both (.set 160) 2) endDay .words = expected 160 2 (some old) ∧
    statement (file both (.set 80) 2) (flows 79) endDay .words =
      statement (history 80 2) (flows 79) endDay .words ∧
    statement (file both (.set 160) 2) (flows 79) endDay .words =
      statement (history 160 2) (flows 79) endDay .words ∧
    resolve (file mixed .cancel 2) endDay .words = none ∧
    resolve (file (book [free,amountRule]) (.set 160) 2) endDay .words =
      expected 160 2 (some old) := by
  repeat' first | apply And.intro | rfl

def response (x : History Conditions) (a : Answer) := {x with reply := some a}
def silence (x : History Conditions) := {x with reply := none}
def yes80 := Reserved.Trial.reply (ask mixed (.set 80))

theorem assentOfBeneficiary :
    receipt (silence (history 80)) endDay = none ∧
    receipt (consent (silence (history 160))) endDay = none ∧
    receipt (response (history 80) {yes80 with accepts := false}) endDay = none ∧
    receipt (response (history 80) {yes80 with letter := {letter with signer := 2}}) endDay = none ∧
    receipt (response (history 80) {yes80 with letter := {letter with to := 2}}) endDay = none ∧
    receipt (response (history 80) {yes80 with on := ask mixed .cancel}) endDay = none ∧
    receipt (response (history 80) {yes80 with on := ask both (.set 80)}) endDay = none ∧
    receipt (response (history 80) yes80) ⟨14,1⟩ = none ∧
    receipt (response (history 80) yes80) ⟨14,2⟩ = some ⟨14,2⟩ := by
  repeat' first | apply And.intro | rfl


theorem copies :
    receipt (file {mixed with trail := {mixed.trail with onward := both.trail.onward}}
      (.set 80) 5) endDay = none ∧
    receipt (file {mixed with trail := {mixed.trail with certify := both.trail.certify}}
      (.set 80) 5) endDay = none ∧
    receipt (file {mixed with trail := {mixed.trail with signature := none}}
      (.set 80) 5) endDay = none ∧
    receipt (file {mixed with trail := {mixed.trail with inventory := .conflict}}
      (.set 80) 5) endDay = none ∧
    receipt (file {mixed with trail := {mixed.trail with onward := none}}
      (.set 80) 5) endDay = none ∧
    receipt {history 80 with offer := {(history 80).offer with source := bank}} endDay = none ∧
    receipt (history 80) ⟨21,1⟩ = none := by
  repeat' first | apply And.intro | rfl

def channel : Rule := {amountRule with form := some (.specified .electronic 8)}
def missing : Rule := {amountRule with condition := some 12}
def conditional := book [missing,free]
def clipped := book [{amountRule with scope := .reduceFixed},free]

theorem noBorrowing :
    revoke conditional (ask conditional .cancel) endDay = true ∧
    receipt (file conditional (.set 80) 2) endDay = none ∧
    receipt (file {conditional with events := [12]} (.set 80) 2) endDay = some ⟨14,2⟩ ∧
    revoke {conditional with events := [12]} (ask conditional .cancel) endDay = false ∧
    receipt (file (book [free]) (.set 80) 2) endDay = none ∧
    receipt (file (book [amountRule]) (.set 80) 2) endDay = some ⟨14,2⟩ ∧
    receipt (file (book [channel,missing,free]) (.set 80) 2) endDay = none ∧
    receipt (file clipped (.set 80) 2) endDay = some ⟨14,2⟩ ∧
    receipt (file clipped (.set 160) 2) endDay = none ∧
    receipt (file (book [amountRule,{amountRule with withAssent := false}]) (.set 80) 2)
      endDay = none := by
  repeat' first | apply And.intro | rfl

theorem onePosition :
    resolve (consent (history 80 4) 5) endDay .words = expected 80 4 (some proposed) ∧
    resolve (consent (history 80 5) 5) endDay .words = expected 80 5 (some old) ∧
    resolve (consent (history 80 6) 5) endDay .words = expected 80 6 (some old) ∧
    resolve (consent (history 160) 4) endDay .words = expected 160 5 (some old) ∧
    resolve (consent (history 160) 5) endDay .words = expected 160 5 (some old) ∧
    resolve (consent (history 160) 6) ⟨14,5⟩ .words = expected 160 5 (some old) ∧
    resolve (consent (history 160) 6) ⟨14,6⟩ .words = expected 160 5 (some proposed) := by
  repeat' first | apply And.intro | rfl

def mutate (s : Signed Subject Conditions) := resolve (attach (history 80) s) endDay .words
def sign80 := signed (history 80) 6
def ownOnly := attach (history 80) {sign80 with issuerAgrees := false}

theorem assentBounds :
    mutate (signed (history 81) 6) = expected 80 5 (some old) ∧
    mutate {sign80 with signer := 1} = expected 80 5 (some old) ∧
    mutate {sign80 with addressee := 1} = expected 80 5 (some old) ∧
    mutate {sign80 with accepts := false} = expected 80 5 (some old) ∧
    mutate {sign80 with paper := {sign80.paper with revision := 42}} = expected 80 5 (some old) ∧
    mutate {sign80 with paper := {sign80.paper with changed := ⟨sign80.paper.changed.act,18⟩}} =
      expected 80 5 (some old) ∧
    mutate {sign80 with paper := {sign80.paper with after := {proposed with ceiling := 94}}} =
      expected 80 5 (some old) ∧
    mutate {sign80 with paper := {sign80.paper with after := {proposed with back := 4}}} =
      expected 80 5 (some old) ∧
    resolve ownOnly endDay .words = expected 80 5 (some old) ∧
    mutate sign80 = expected 80 5 (some proposed) := by
  repeat' first | apply And.intro | rfl

theorem ownNotEnough :
    Own ownOnly ⟨14,5⟩ endDay ∧ ¬ Changed ownOnly.offer ⟨14,5⟩ endDay ownOnly.docs ∧
    statement ownOnly (flows 79) endDay .words = some (⟨79,1,0⟩,some ⟨79,69,5,10⟩) := by
  refine ⟨⟨{sign80 with issuerAgrees := false},List.Mem.head _,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
  rw [← found_iff]
  exact Bool.false_ne_true

def direct := file (book [amountRule,free] 1) (.set 80) 5
def partialDocs := {history 80 with docs := ⟨[],.partialList⟩}
def contradictory := {history 80 with docs := ⟨[sign80],.conflict⟩}

theorem unresolved :
    resolve partialDocs endDay .words = expected 80 5 none ∧
    resolve contradictory endDay .words = expected 80 5 none ∧
    resolve direct endDay .words = expected 80 5 none ∧
    resolve direct endDay .purpose = expected 80 5 (some old) ∧
    resolve (consent direct) endDay .words = expected 80 5 (some proposed) ∧
    statement direct (flows 79) endDay .words = some (⟨79,1,0⟩,none) ∧
    statement partialDocs (flows 79) endDay .words = some (⟨79,1,0⟩,none) ∧
    statement contradictory (flows 79) endDay .words = some (⟨79,1,0⟩,none) := by
  repeat' first | apply And.intro | rfl

def starting : Conditions := ⟨120,7,11⟩
def lower : Conditions := ⟨60,9,3⟩
def down := file mixed (.set 80) 2 starting lower
def up (extra : Nat) := file mixed (.set 160) 2 starting {starting with ceiling := 120 + extra}
def justWire (n : Nat) := {flows n with paid := []}

theorem after79 :
    statement down (justWire 79) endDay .words = some (⟨79,1,0⟩,some ⟨79,79,7,11⟩) ∧
    statement (up 10) (justWire 79) endDay .words = some (⟨79,81,0⟩,some ⟨79,79,7,11⟩) ∧
    statement down (flows 79) endDay .words = some (⟨79,1,0⟩,some ⟨79,69,5,10⟩) ∧
    statement (up 10) (flows 79) endDay .words = some (⟨79,81,0⟩,some ⟨79,69,5,10⟩) ∧
    statement (consent down 3) (flows 79) endDay .words =
      some (⟨79,1,0⟩,some ⟨79,50,7,2⟩) ∧
    statement (consent (history 80)) (flows 79) endDay .words =
      some (⟨79,1,0⟩,some ⟨79,69,7,2⟩) ∧
    statement (consent (history 160)) (flows 79) endDay .words =
      some (⟨79,81,0⟩,some ⟨79,69,7,2⟩) ∧
    statement down (flows 81) endDay .words = none ∧
    statement (up 10) (flows 81) endDay .words = some (⟨81,79,0⟩,some ⟨81,71,5,10⟩) := by
  repeat' first | apply And.intro | rfl



theorem hiddenLimit :
    observe (up 10) endDay .words Conditions.ceiling = some 120 ∧
    observe (consent (up 10) 3) endDay .words Conditions.ceiling = some 130 ∧
    observe (consent (up 40) 3) endDay .words Conditions.ceiling = some 160 ∧
    statement (consent (up 10) 3) (flows 79) endDay .words =
      statement (up 10) (flows 79) endDay .words ∧
    statement (up 10) (justWire 150) endDay .words = some (⟨150,10,0⟩,some ⟨150,120,7,11⟩) ∧
    statement (consent (up 10) 3) (justWire 150) endDay .words =
      some (⟨150,10,0⟩,some ⟨150,130,7,11⟩) ∧
    statement (consent (up 40) 3) (justWire 150) endDay .words =
      some (⟨150,10,0⟩,some ⟨150,150,7,11⟩) ∧
    statement (consent (up 10) 3) (flows 150) endDay .words =
      some (⟨150,10,0⟩,some ⟨150,120,5,10⟩) := by
  repeat' first | apply And.intro | rfl



theorem afterWire :
    resolve (consent down 8) endDay .words = expected 80 2 (some lower) ∧
    statement (consent down 7) (flows 79) endDay .words =
      some (⟨79,1,0⟩,some ⟨79,50,7,2⟩) ∧
    statement (consent down 8) (flows 79) endDay .words =
      some (⟨79,1,0⟩,some ⟨79,69,5,10⟩) ∧
    statement (consent down 8) (flows 79) ⟨14,7⟩ .words =
      some (⟨79,1,0⟩,some ⟨79,79,7,11⟩) := by
  repeat' first | apply And.intro | rfl

def wire79 := (flows 79).wire
def badRecipient := {wire79 with what := {wire79.what with recipient := 2}}
def unrelated := {Pact.Trial.counter with deal := 18}
def wrongPurpose := {Pact.Trial.rent with what := {Pact.Trial.rent.what with forKey := 1}}

theorem paymentFacts :
    statement down {flows 79 with wire := badRecipient} endDay .words = none ∧
    statement down {flows 79 with deal := 18} endDay .words = none ∧
    statement down (flows 0) endDay .words = none ∧
    statement down (flows 79) ⟨14,6⟩ .words = none ∧
    statement down {flows 79 with paid := [Pact.Trial.rent,unrelated]} endDay .words =
      some (⟨79,1,0⟩,some ⟨79,79,5,11⟩) ∧
    statement down {flows 79 with paid := [wrongPurpose,unrelated]} endDay .words =
      some (⟨79,1,0⟩,some ⟨79,77,7,11⟩) ∧
    statement down {flows 79 with paid := [{Pact.Trial.rent with uid := wire79.uid}]}
      endDay .words = none := by
  repeat' first | apply And.intro | rfl



def another := {wire79 with uid := 16, time := ⟨15,1⟩, what := {wire79.what with units := 1}}
def twoWires := {flows 79 with paid := [another]}
theorem secondPayment :
    Trace.ordered [wire79,another] = true ∧
    statement down twoWires ⟨14,9⟩ .words = some (⟨79,1,0⟩,some ⟨79,79,7,11⟩) ∧
    statement down twoWires ⟨15,1⟩ .words = none := by
  repeat' first | apply And.intro | rfl

def termCase (n : Nat) : History (Conditions × Nat) :=
  let x := history n
  ⟨x.issue,⟨base,40,x.offer.changed,41,(old,12),(proposed,18)⟩,x.reply,⟨[],.complete⟩⟩

def termRule : Rule := {Reserved.Trial.via with withAssent := true}
def expiry (b : Bool) : History Conditions :=
  let x := book [termRule,{free with withAssent := b}]
  let p := Reserved.Trial.ask x.book (.expiry 19) .electronic (some 8)
  ⟨x,⟨base,40,⟨p,17⟩,41,old,proposed⟩,some (Reserved.Trial.reply p),⟨[],.complete⟩⟩

theorem deadline :
    observe (termCase 80) endDay .words Prod.snd = some 12 ∧
    observe (termCase 160) endDay .words Prod.snd = some 12 ∧
    observe (expiry true) endDay .words id = some old ∧
    observe (expiry false) endDay .words id = some old ∧
    receipt (silence (expiry false)) endDay = none ∧
    statement (expiry false) (flows 79) endDay .words = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Revision.Pact.Reservation.Tests
