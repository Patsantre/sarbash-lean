import Dogma.SeriesDateCheck
import Dogma.SeriesTrials
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 45000
namespace Dogma.Repeat.Common.Series.Dates.Tests
open Life Life.Ledger Revision Integrated Comparison Pair.Trials Series.Tests Dogma.Pilot

def twoEvenings (who : Path) (hasDoc := true) :=
  let pay := match who with
    | .refund => Fact.paid 1 4 2 1
    | _ => Fact.paid 2 4 2 1
  let i := history 2 (owing++[tick 7 (.paid 1 4 2 1),{tick 8 pay with day:=2}])
    [⟨7,5,.refund⟩,⟨8,4,who⟩]
  let b := i.base.story
  {i with base:={i.base with story:={b with through:=some 2,raw:={b.raw with asOf:=2}}}
          documents:=if hasDoc then [⟨110,⟨4,1,6,4,2,1⟩⟩] else []}
def plan (r : ElectionRule) (u : Pair.Unit := .each) : File :=
  {agenda [4,5] u with plan:=⟨context,r,.filing1239⟩}

def nightly (i : Integrated.Request) (f : File) (d : Day) :=
  (localVersions i f d).map (fun v => v.course.map fun x =>
    (x.row.result,x.history.filedFully,x.history.actual.paid))
def trail (i : Integrated.Request) (f : File) (days := [1]) :=
  (Public.evenings i f days).map fun s =>
    s.map fun a => (a.1,a.2.course.map fun x => (origin x,picked f x,x.history.actual.paid))
def over := twoEvenings .refund
def followsDoc := twoEvenings .repeatRegress
def recordedOnly := twoEvenings .refund false

inductive Finding where
  | errorAt (d : Day)
  | notHeld (d : Day)
  | issue (d : Day)
  | empty (d : Day)
  | order (d t : Day)
  | accepted (number : Nat)
  deriving Repr, DecidableEq

def answer (i : Integrated.Request) (f : File) (ds := [1]) :=
  match Public.checkDates i f ds with
  | .ok ss => Finding.accepted ss.length
  | .error (.order a b) => .order a b
  | .error (.journal d _) => .errorAt d
  | .error (.series d _) => .issue d
  | .error (.noReading d) => .empty d
  | .error (.notHeld d) => .notHeld d

theorem noReplacement :
    nightly over (plan .whenSilent) 1=[[(.due 2 1 1 1,true,0),(.refund,false,1)]] ∧
    nightly over (plan .whenSilent) 2=[[(.refund,true,1),(.refund,false,1)]] ∧
    answer over (plan .whenSilent)=.notHeld 1 ∧
    nightly over (plan .fullDocument) 1=[[(.due 2 1 1 1,true,0),(.refund,false,1)]] ∧
    nightly over (plan .fullDocument) 2=[] ∧
    answer over (plan .fullDocument)=.empty 2 ∧
    answer over (plan .recorded)=.accepted 1 ∧
    nightly over (plan .recorded) 1=[[(.unchosen,true,0),(.refund,false,1)]] := by
  repeat' first | apply And.intro | rfl

theorem continuation :
    trail followsDoc (plan .fullDocument)=
      [[(1,[(4,some .repeatRegress,0),(5,some .refund,1)]),
        (2,[(4,some .repeatRegress,1),(5,some .refund,1)])]] ∧
    trail recordedOnly (plan .fullDocument .together)=
      [[(1,[(4,none,0),(5,some .refund,1)]),(2,[(4,some .refund,1),(5,some .refund,1)])]] ∧
    answer followsDoc (plan .fullDocument .together)=.empty 2 ∧
    answer followsDoc (plan .fullDocument) [1,1]=.order 1 1 ∧
    answer followsDoc (plan .fullDocument) [2]=.order 2 2 ∧
    answer followsDoc (plan .fullDocument) [3]=.order 3 2 ∧
    answer followsDoc {plan .fullDocument with costs:=(agenda [4]).costs}=.issue 2 := by
  repeat' first | apply And.intro | rfl

def threeDates :=
  let i := twoEvenings .repeatRegress
  let b := i.base.story
  {i with base:={i.base with story:={b with through:=some 3,raw:={b.raw with asOf:=3}}}}

theorem longer :
    answer threeDates (plan .fullDocument) [1,2]=.accepted 1 ∧
    answer threeDates (plan .fullDocument) [2,1]=.order 2 1 ∧
    answer threeDates (plan .fullDocument .together) [1,2]=.empty 3 := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.Common.Series.Dates.Tests
