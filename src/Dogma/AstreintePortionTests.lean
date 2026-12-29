import Dogma.AstreintePortionBridge
import Dogma.AstreinteCutTests
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Dogma.Redress.Nature.Choice.Act.Portion.Tests
open Cut (Entry)
open Cut.Tests (w loan principal cashFor onceAt)
open Act.Tests (bank)
open Revision

def two : Entry := {principal with time:=⟨8,5⟩,what:={principal.what with units:=2}}
def five : Entry := {principal with uid:=42,time:=⟨12,4⟩,what:={principal.what with units:=5}}
def seven := bank 51 11 2 7
def restFee := bank 52 13 1 26
def book : Cash := [two,seven,five,restFee]
def mixed : Terms := ⟨.full,true,fun e => some (if e.uid=42 then .enforced else .voluntary)⟩
def own : Terms := {mixed with mode:=fun _ => some .voluntary}
def earlyStop : Terms := {mixed with basis:=.first}
def later := Moment.mk 15 0
def before := Moment.mk 12 3
def endAt := Moment.mk 12 4
def inspectAt (t : Moment) (xs : Cash := book) (p := mixed) (r := loan) :=
  run w p (cashFor loan xs t) r

def part : Status := ⟨⟨2,5,0⟩,2,0,none,none,true,true,true,false⟩
def late := {part with mayCollect:=true}
def done : Status := ⟨⟨7,0,0⟩,2,5,some endAt,some endAt,true,false,false,false⟩
def firstDate := Moment.mk 8 5
def zero : Account := ⟨0,0,0⟩
def full : Account := ⟨7,26,0⟩
def paid : Account := ⟨33,0,0⟩


theorem singleBoundary :
    Cut.run w (cashFor loan [two] before) loan=none ∧
    Cut.run w (cashFor loan [two,five] endAt) loan=none ∧
    Cut.run w (cashFor loan [principal] endAt) loan=
      some ((true,false,some .voluntary,0),zero) ∧
    Cut.examine w {loan with delivered:=some ⟨principal,.enforced⟩} endAt=none ∧
    Cut.examine w (onceAt loan) ⟨9,0⟩=some (true,true,none,0) ∧
    Cut.examine w (onceAt loan) ⟨9,1⟩=some (true,true,none,11) := by
  repeat' first | apply And.intro | rfl

theorem grace :
    inspectAt ⟨8,3⟩=some ⟨⟨⟨0,7,0⟩,0,0,none,none,false,true,false,false⟩,0,zero⟩ ∧
    inspectAt ⟨8,4⟩=some ⟨⟨⟨0,7,0⟩,0,0,none,none,true,true,true,false⟩,0,zero⟩ ∧
    inspectAt firstDate=some ⟨part,0,zero⟩ ∧
    inspectAt ⟨9,0⟩=some ⟨part,0,zero⟩ ∧
    inspectAt ⟨9,1⟩=some ⟨late,0,zero⟩ ∧
    inspectAt ⟨10,0⟩=some ⟨late,11,⟨0,11,0⟩⟩ ∧
    inspectAt ⟨10,0⟩ book mixed {loan with forceAfter:=some ⟨10,0⟩}=
      some ⟨part,11,⟨0,11,0⟩⟩ ∧
    inspectAt ⟨10,0⟩ book mixed (move loan 11)=some ⟨late,0,zero⟩ ∧
    inspectAt ⟨10,0⟩ book mixed {loan with award:=0}=some ⟨late,0,zero⟩ := by
  repeat' first | apply And.intro | rfl

theorem portions :
    inspectAt ⟨11,1⟩=some ⟨late,22,⟨0,22,0⟩⟩ ∧
    inspectAt ⟨11,2⟩=some ⟨late,22,⟨7,15,0⟩⟩ ∧
    inspectAt before=some ⟨late,33,full⟩ ∧
    inspectAt endAt=some ⟨done,33,full⟩ ∧
    inspectAt ⟨13,0⟩=some ⟨done,33,full⟩ ∧
    inspectAt ⟨13,1⟩=some ⟨done,33,paid⟩ ∧
    inspectAt later=some ⟨done,33,paid⟩ ∧
    inspectAt later book own=some ⟨{done with voluntary:=7,enforced:=0},33,paid⟩ ∧
    inspectAt later [two]=some ⟨late,66,⟨0,66,0⟩⟩ ∧
    inspectAt later [two,seven]=some ⟨late,66,⟨7,59,0⟩⟩ := by
  repeat' first | apply And.intro | rfl

def atGrace := {five with time:=⟨9,0⟩}
def afterGrace := {five with time:=⟨9,1⟩}
def early (d : Moment) (n k : Nat) : Status :=
  {done with voluntary:=n,enforced:=k,completed:=some d,capped:=some d}

theorem enforcement :
    inspectAt later [two,atGrace] mixed=none ∧
    inspectAt later [two,atGrace] own=some ⟨early ⟨9,0⟩ 7 0,0,zero⟩ ∧
    inspectAt later [two,afterGrace] mixed=some ⟨early ⟨9,1⟩ 2 5,0,zero⟩ ∧
    inspectAt later [two,afterGrace] mixed (onceAt loan)=
      some ⟨early ⟨9,1⟩ 2 5,11,⟨0,11,0⟩⟩ ∧
    inspectAt later [two,atGrace] own (onceAt loan)=some ⟨early ⟨9,0⟩ 7 0,0,zero⟩ ∧
    inspectAt later book {mixed with collection:=false}=none ∧
    inspectAt later book {own with collection:=false}=
      some ⟨{done with voluntary:=7,enforced:=0},33,paid⟩ ∧
    inspectAt later book mixed {loan with forceAfter:=none}=none ∧
    inspectAt later book mixed {loan with forceAfter:=some endAt}=none ∧
    inspectAt later book mixed {loan with forceAfter:=some before}=some ⟨done,33,paid⟩ ∧
    inspectAt later book mixed {loan with forceAfter:=some ⟨8,3⟩}=none ∧
    inspectAt later [two] {own with mode:=fun _ => none}=none ∧
    inspectAt later [two] {own with mode:=fun _ => some .enforced}=none := by
  repeat' first | apply And.intro | rfl

def partialLate := {two with time:=⟨10,1⟩}

theorem discretion :
    inspectAt endAt [two,five]=some ⟨done,33,⟨0,33,0⟩⟩ ∧
    inspectAt endAt [two,five] earlyStop=some ⟨{done with capped:=some firstDate},0,zero⟩ ∧
    inspectAt before [two,five] earlyStop=some ⟨{late with capped:=some firstDate},0,zero⟩ ∧
    inspectAt endAt [partialLate,seven,five]=some ⟨done,33,full⟩ ∧
    inspectAt endAt [partialLate,seven,five] earlyStop=
      some ⟨{done with capped:=some ⟨10,1⟩},11,⟨7,4,0⟩⟩ ∧
    inspectAt endAt book earlyStop=none ∧
    run Cut.Tests.strict mixed (cashFor loan [two] before) loan=none ∧
    run Cut.Tests.strict mixed (cashFor loan [two] before) {loan with award:=0}=
      some ⟨late,0,zero⟩ ∧
    inspectAt before [two] mixed (Cut.Tests.withoutMotion loan)=none ∧
    inspectAt before [two] mixed {loan with x:={loan.x with case:={loan.x.case with
      route:=.treasury}}}=none := by
  repeat' first | apply And.intro | rfl

def duplicate := {seven with uid:=two.uid}
def moved := {five with time:=⟨12,5⟩}
def bigger := {five with what:={five.what with units:=6}}
def four := {five with what:={five.what with units:=4}}

theorem challenge :
    inspectAt endAt [two,seven,moved]=some ⟨late,33,full⟩ ∧
    inspectAt endAt [two,seven,four]=some
      ⟨{late with principal:=⟨6,1,0⟩,enforced:=4},33,full⟩ ∧
    inspectAt before [two,seven,bigger]=inspectAt before ∧
    inspectAt endAt [two,seven,bigger]=none ∧
    inspectAt ⟨11,1⟩ [two,duplicate]=inspectAt ⟨11,1⟩ ∧
    inspectAt ⟨11,2⟩ [two,duplicate]=none ∧
    inspectAt later [two,two,five]=none ∧
    inspectAt later [two,seven,seven,five]=none ∧
    inspectAt later [two,{five with uid:=two.uid}]=none ∧
    inspectAt later [two,{seven with time:=two.time},five]=none ∧
    inspectAt later [two,{seven with time:=⟨9,3⟩},five]=none ∧
    inspectAt later [two,bank 51 10 2 12,five]=none ∧
    inspectAt later [two,seven,five,bank 52 13 1 27]=none ∧
    inspectAt later [two,seven,five,{restFee with uid:=22}]=none ∧
    inspectAt later [two,five,seven]=none := by
  repeat' first | apply And.intro | rfl

def miss (e : Entry) : Option Answer := inspectAt endAt [two,e]
def diverted (e : Entry) := inspectAt endAt [two,e,five]

theorem parties :
    miss {five with what:={five.what with giver:=4}}=some ⟨late,33,⟨0,33,0⟩⟩ ∧
    miss {five with what:={five.what with recipient:=4}}=some ⟨late,33,⟨0,33,0⟩⟩ ∧
    miss {five with what:={five.what with forKey:=8}}=some ⟨late,33,⟨0,33,0⟩⟩ ∧
    miss {five with deal:=8}=some ⟨late,33,⟨0,33,0⟩⟩ ∧
    miss {five with what:={five.what with object:=.money 2}}=some ⟨late,33,⟨0,33,0⟩⟩ ∧
    diverted {seven with what:={seven.what with giver:=4}}=some ⟨done,33,⟨0,33,0⟩⟩ ∧
    diverted {seven with what:={seven.what with recipient:=4}}=some ⟨done,33,⟨0,33,0⟩⟩ ∧
    diverted {seven with what:={seven.what with object:=.money 2}}=some ⟨done,33,⟨0,33,0⟩⟩ ∧
    diverted {seven with what:={seven.what with forKey:=8}}=some ⟨done,33,⟨0,33,0⟩⟩ ∧
    diverted {seven with what:={seven.what with forKey:=7}}=none := by
  repeat' first | apply And.intro | rfl


def opened : Archive.Opened := ⟨1,⟨1,1⟩⟩


def initial : Life.Event := ⟨1,7,1,1,.opened⟩
def firstWire : Life.Event := ⟨41,7,8,5,.paid 2 3 2 2⟩
def lastWire : Life.Event := ⟨42,7,12,4,.paid 2 3 2 5⟩
def request (day : Nat) (es : List Life.Event) :=
  let i : Revision.Input :=
    ⟨⟨⟨⟨7,3,2,4,5,7,true⟩,day,initial::es⟩,some day,FullThird.Probe.controlRules⟩,{},{}⟩
  Integrated.Tests.recorded i

def q1 := request 12 [firstWire]
def q2 := request 12 [firstWire,lastWire]
def archive (q : Integrated.Request) (t : Moment) (p := mixed) (xs := book) (r := loan) :=
  (Archive.applyTo q opened w p (cashFor loan xs t) r).map fun z =>
    (z.1.answer.principal.book.cash,z.1.answer.principal.book.remaining,z.2)

theorem strict :
    archive q1 before=.ok (2,5,some ⟨late,33,full⟩) ∧
    archive q2 endAt=.ok (7,0,some ⟨done,33,full⟩) ∧
    archive q2 endAt own=.ok (7,0,some ⟨{done with voluntary:=7,enforced:=0},33,full⟩) ∧
    archive q2 endAt mixed [two,five]=.ok (7,0,some ⟨done,33,⟨0,33,0⟩⟩) ∧
    archive q2 endAt mixed book (move loan 10)=.ok (7,0,some ⟨done,22,⟨7,15,0⟩⟩) ∧
    archive q1 endAt=.ok (2,5,none) ∧ archive q2 before=.ok (7,0,none) ∧
    archive q2 endAt mixed [two,duplicate,five]=.ok (7,0,none) ∧
    archive q2 endAt mixed [two,four]=.ok (7,0,none) ∧
    (Integrated.evaluate (request 12 [firstWire,firstWire]) Integrated.strict).toOption=none := by
  repeat' first | apply And.intro | rfl

theorem notDetermined :
    ¬∃ f : Integrated.Request → Nat, ∀ p a,
      archive q2 endAt p=.ok (7,0,some a) → f q2=a.main.enforced := by
  rintro ⟨f,h⟩
  have x : f q2=5 := h mixed ⟨done,33,full⟩ strict.2.1
  have y : f q2=0 := h own ⟨{done with voluntary:=7,enforced:=0},33,full⟩ strict.2.2.1
  omega




theorem opportunity :
    Eligible w.policy loan.x.case.suit loan.x.case.date ∧
    inspectAt before [two] own=inspectAt before [two,five] own ∧
    inspectAt before [two] own=some ⟨late,33,⟨0,33,0⟩⟩ ∧
    late.mustPay=true ∧ late.mayCollect=true ∧
    inspectAt later [two] own=some ⟨late,66,⟨0,66,0⟩⟩ ∧
    inspectAt later [two,five] own=some
      ⟨{done with voluntary:=7,enforced:=0},33,⟨0,33,0⟩⟩ := by
  refine ⟨(admits_iff ..).mp rfl,?_⟩
  repeat' first | apply And.intro | rfl



theorem shadows :
    inspectAt before book mixed (Cut.closing loan (some endAt))=inspectAt before ∧
    inspectAt endAt book mixed (Cut.closing loan (some endAt))=none ∧
    inspectAt before book mixed (Cut.Tests.completed loan endAt)=inspectAt before ∧
    inspectAt endAt book mixed (Cut.Tests.completed loan endAt)=none ∧
    inspectAt before book mixed (Cut.Tests.paid loan five)=inspectAt before ∧
    inspectAt endAt book mixed (Cut.Tests.paid loan five)=none ∧
    run w mixed (Cut.Tests.confirm (cashFor loan book before) five) loan=inspectAt before ∧
    run w mixed (Cut.Tests.confirm (cashFor loan book endAt) five) loan=none ∧
    inspectAt before book mixed {loan with forceAfter:=some endAt}=
      inspectAt before book mixed {loan with forceAfter:=none} ∧
    inspectAt before book mixed {loan with forceAfter:=some endAt}=some ⟨part,33,full⟩ ∧
    inspectAt before book mixed {loan with forceAfter:=some ⟨12,2⟩}=some ⟨late,33,full⟩ ∧
    inspectAt ⟨8,4⟩ book mixed {loan with effective:=some firstDate}=
      inspectAt ⟨8,4⟩ book mixed {loan with effective:=none} ∧
    inspectAt ⟨8,4⟩ book mixed {loan with effective:=some firstDate}≠inspectAt ⟨8,4⟩ := by
  repeat' first | apply And.intro | rfl | decide



def oncePaid := {principal with time:=endAt}
def taken : Terms := {mixed with mode:=fun _ => some .enforced}
theorem onePayment :
    Cut.run w (cashFor loan [seven,oncePaid] endAt) loan=
      some ((true,false,some .voluntary,33),full) ∧
    inspectAt endAt [seven,oncePaid] own=some ⟨early endAt 7 0,33,full⟩ ∧
    inspectAt endAt [seven,oncePaid] taken=some ⟨early endAt 0 7,33,full⟩ ∧
    Cut.run w (cashFor loan [seven,oncePaid] endAt)
      {loan with delivered:=some ⟨oncePaid,.enforced⟩}=none ∧
    inspectAt later [two,seven,{five with time:=⟨11,3⟩}]=
      some ⟨early ⟨11,3⟩ 2 5,22,⟨7,15,0⟩⟩ ∧
    inspectAt later [two,seven,{five with time:=⟨13,3⟩}]=
      some ⟨early ⟨13,3⟩ 2 5,44,⟨7,37,0⟩⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Nature.Choice.Act.Portion.Tests
