import Dogma.AssignmentGround
import Dogma.OffsetBeforeTests
import Dogma.OffsetFirstLetter
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 36000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers.Trials
open Forms
open Window.Probes (fileAt bars wall strip barUntil)
open Verified.Trial (cap limited)

def caseOf (f : File) : Docket :=
  {f,bars:=bars f [],instant:=day 20,known:=day 20}
def base := caseOf (fileAt 9)
def claim (x : Docket) := (title x).map (fun s => (s.prior.b.units,s.acquired.b.units))
def net (x : Docket) (n := statement 40) :=
  match act x n with
  | .ok (.ok (.posted s z)) => some (z.cash,s.prior.b.units,z.left,z.counter,z.net)
  | _ => none
def yes := some (10,30,20,10,40)
def block (xs : List Window.Bar) := {base with bars:=bars base.f xs}
def low (k : Nat) := {base with controls:=cap k}
def opening (d : Option Moment) := {base with f:={base.f with recordedBirth:=d}}
def postbox (m : Cut.Mailbox) := {base with f:={base.f with mail:=m}}

theorem rightAndAct :
    claim base=.ok (30,60) ∧ claim (caseOf (fileAt 11))=.ok (30,60) ∧
    net base=yes ∧ net (caseOf (fileAt 11))=none ∧
    actual base none=none ∧ possible base=.ok (.ok .yes) ∧
    actual base (some (statement 40 20))=some (.ok (.ok .denied)) ∧
    net base (statement 40 30 19)=none ∧
    claim {base with controls:=limited 59}=.error .requiresDecision ∧
    claim {base with controls:=limited 60}=.ok (30,60) ∧
    possible {base with controls:=limited 59}=.ok (.error .requiresDecision) ∧
    net {base with controls:=limited 60}=yes ∧
    net base (statement 51)=some (10,30,10,0,50) := by
  repeat' first | apply And.intro | rfl

theorem documents :
    possible (opening none)=.error .noBirth ∧
    possible (opening (some (day 4)))=.error .badBirth ∧
    claim (opening (some (day 4)))=.error .inconsistent ∧
    possible (postbox (mail []))=.error (.mailbox .absent) ∧
    possible (postbox (mail [] false))=.error (.mailbox .unknown) ∧
    possible (postbox {mail [] false with consistent:=false})=.error (.mailbox .conflict) ∧
    claim (postbox (mail [] false))=.ok (30,60) ∧
    possible {base with bars:={base.bars with counter:={base.bars.counter with deal:=99}}}=.error .counter ∧
    possible {base with bars:={base.bars with original:={base.bars.original with units:=60}}}=.error .original ∧
    possible {base with bars:={base.bars with complete:=.unknown}}=.error (.evidence .unknown) ∧
    possible (block [⟨day 3,day 3⟩])=.error .malformed := by
  repeat' first | apply And.intro | rfl

def whenAt (b a : Moment) (m : Term) (v : Cut.View) :=
  let f := {FirstLetter.first b a m with recordedBirth:=some (day 1)}
  {caseOf f with view:=v}
def e : Moment := ⟨10,1⟩
def u : Moment := ⟨10,2⟩
def l : Moment := ⟨10,3⟩

theorem oneDay :
    net (whenAt e e (.on e) .realBefore)=yes ∧
    net (whenAt e e (.on u) .list321)=none ∧
    net (whenAt e e (.on u) .words322)=none ∧
    net (whenAt e l .demand .list321)=yes ∧
    net (whenAt e l .demand .words322)=yes ∧
    net (whenAt e l .demand .realBefore)=none ∧
    net (whenAt u u .demand .list321)=none ∧
    net (whenAt u u .demand .words322)=yes ∧
    net (whenAt u u .demand .realBefore)=none ∧
    net (whenAt e u .missing .codeStrict)=yes ∧
    net (whenAt u u .missing .codeInclusive)=yes ∧
    net (whenAt e l .demand .codeInclusive)=none := by
  repeat' first | apply And.intro | rfl

theorem threeTimes :
    possible {base with f:={base.f with mayPay:=false}}=.ok (.ok .no) ∧
    net {base with f:={base.f with freeBefore:=false}}=yes ∧
    possible (block [wall,strip])=.ok (.ok .no) ∧
    possible (block [strip,wall])=.ok (.ok .no) ∧
    possible (block [wall,{strip with since:=⟨9,5⟩}])=.ok (.ok .yes) ∧
    possible (block (barUntil 11))=.ok (.ok .no) ∧
    possible {block (barUntil 11) with recall:=.someEarlier}=.ok (.ok .yes) ∧
    net {block (barUntil 11) with recall:=.someEarlier}=yes ∧
    net (block (barUntil 10))=yes ∧
    possible (block [⟨day 20,day 21⟩])=.ok (.ok .no) ∧
    act (block [⟨day 20,day 21⟩]) (statement 40)=.ok (.ok .prohibited) ∧
    possible {block [⟨day 20,day 21⟩] with view:=.list321}=.ok (.ok .no) ∧
    net (block [⟨⟨20,1⟩,day 21⟩])=yes := by
  repeat' first | apply And.intro | rfl

def risk (x : Docket) (a : Accepted) (ok := true) := basis x .accepted [a] ok
def waiver := named base.f
def result (ok : Evidence) := inspect base (some (statement 40)) [waiver] ok

theorem riskAndPosting :
    claim (low 3)=.ok (30,60) ∧
    act (low 3) (statement 40)=.ok (.ok .prohibited) ∧
    possible (low 3)=.ok (.ok .yes) ∧
    net (low 3) (statement 3)=some (10,30,57,47,3) ∧
    possible (low 0)=.ok (.ok .no) ∧
    risk base waiver=.ok (.ok .no) ∧
    risk base waiver false=.ok (.ok .yes) ∧
    risk base {waiver with opposite:={waiver.opposite with deal:=99}}=.ok (.ok .yes) ∧
    risk base {waiver with opposite:={waiver.opposite with key:=8}}=.ok (.ok .yes) ∧
    basis base .general [waiver] true=.ok (.ok .yes) ∧
    (result .unknown).allocated=[(false,.ok (.ok .yes)),(true,.ok (.ok .no))] ∧
    (result .conflict).allocated=[] ∧
    (result .yes).response=actual base (some (statement 40)) ∧
    (inspect base none [waiver] .yes).general=.ok (.ok .yes) ∧
    (inspect base none [waiver] .yes).response=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Triangle.ByAssignment.Current.Papers.Trials
