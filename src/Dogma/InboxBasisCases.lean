import Dogma.InboxBasisDisplay
import Dogma.InboxOnlyCases
import Dogma.InboxTrials
set_option autoImplicit false
set_option maxHeartbeats 44300000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)

namespace Cases
open Only.Cases

def cut (v : Reading) (i : Integrated.Request) (s := late) (qq := q .receipt1238) :=
  (display v i s qq).map fun a => (a.1, a.2.2.toOption.map fun ts =>
    ts.map fun b => b.2.toOption.map fun vs => vs.map fun z =>
      (z.1,z.2.map fun w => (w.information.noRetention,w.selected,w.fullForm,
        w.received.fromDebtor,w.returned,w.effect)))

def twice (ret : Option Bool) := history [selfPaid,extra] [] [] [] 100 ret
def staged (ret : Option Bool) (n := 100) :=
  history [selfPaid,extra] [] [applyFor n] [] 100 ret
def partialCash (ret : Option Bool) :=
  history [selfPaid,extra,first] [mark 40] [applyFor 100] [] 100 ret
def finalCash (ret : Option Bool) (n := 60) :=
  history [selfPaid,extra,first,row 50 (.paid 2 4 2 n)] [mark 40,mark 50] [applyFor 100] [] 100 ret
def repaid := {finalCash (some false) 60 with payouts:=[restore 60 35]}
def unrelated := history [selfPaid,extra,row 40 (.paid 3 4 2 40)] [mark 40] [applyFor 100] [] 100 (some false)
def marked := history [selfPaid,extra,first] [mark 40,mark 40] [applyFor 100] [] 100 (some false)
def promised := {at20 with base:={at20.base with offers:=[⟨20,.excess,.repeatRegress⟩]}}
def hole := {late with delivered:=⟨.yes,.unknown⟩}
def result (i : Integrated.Request) (v := Reading.separate) := cut v i late (q .receipt1238)

def free := ([Path.refund,Path.repeatRegress],
  [(true,(none : Option Path),false,0,0,Consequence.regular .unchosen)])
def noneOpen (ps : List Path) := (ps,[(false,(none : Option Path),false,0,0,Consequence.regular .unchosen)])
def byItself := noneOpen [.repeatRegress]
def zero := noneOpen []
def request (no : Bool) (full : Bool) (n k : Nat) (r : Consequence) :=
  ([Path.repeatRegress],[(no,some Path.repeatRegress,full,n,k,r)])
def held (n : Nat) := request false true n 0 .retention
def received (n k : Nat) (r : Outcome) := request true true n k (.regular r)
def prior := Stamp.conditional 40 .excluded
def paper := received 0 0 .pending

theorem openCase :
    result (twice (some true)) .shared=some (.certified,some [some [free]]) ∧
    result (twice (some true))=some (.certified,some [some [free]]) ∧
    result (twice (some false)) .shared=some (.certified,some [some [zero]]) ∧
    result (twice (some false))=some (.certified,some [some [byItself]]) ∧
    result (twice none) .shared=some (.certified,some [some [zero,free]]) ∧
    result (twice none)=some (.certified,some [some [byItself,free]]) := by
  repeat' first | apply And.intro | rfl

theorem forms :
    result (staged (some false) 0)=none ∧
    result (staged (some false) 40)=some (.certified,some [some [byItself]]) ∧
    result (staged (some false)) .shared=some (.certified,some [some []]) ∧
    result (staged (some false))=some (.certified,some [some [held 0]]) ∧
    result (staged (some true))=some (.certified,some [some [paper]]) ∧
    result promised=some (.certified,some [some [request true false 0 0 (.regular .pending)]]) ∧
    cut .separate (twice (some false)) hole=some (.certified,none) := by
  repeat' first | apply And.intro | rfl

theorem actualMovement :
    result (partialCash (some false)) .shared=none ∧
    result (partialCash (some false))=some (prior,some [some [held 40]]) ∧
    result (finalCash (some false)) .shared=none ∧
    result (finalCash (some false))=some (prior,some [some [held 100]]) ∧
    result (finalCash none)=some (.conditional 40 .unknown,
      some [some [held 100,received 100 0 (.due 2 1 100 100)]]) ∧
    result repaid=some (prior,some [some []]) := by
  repeat' first | apply And.intro | rfl

theorem errors :
    result (finalCash (some false) 61)=none ∧
    result (finalCash (some false) 0)=none ∧
    result unrelated=none ∧ result marked=none ∧
    (check .separate unrelated late (q .receipt1238)).input=unrelated ∧
    (check .separate (partialCash (some false)) late (q .receipt1238)).original=
      .error (.history (.primary (.recovery 40 (.condition .excluded)))) := by
  repeat' first | apply And.intro | rfl

theorem usual :
    result at40=some (.certified,some [some [received 40 0 (.partialReceipt 40 100)]]) ∧
    result at50=some (.certified,some [some [received 100 0 (.due 2 1 100 100)]]) ∧
    result at60=some (.certified,some [some [received 100 35 (.due 2 1 100 65)]]) ∧
    result at50=result at50 .shared := by
  repeat' first | apply And.intro | rfl

def couple (a b : Option Bool) (rows : List Event := []) (ms : List Model.Recourse := []) :=
  let i := Pair.Trials.history 2
    ([{Comparison.tick 4 (.paid 4 1 2 1) with order:=14},
      {Comparison.tick 7 (.paid 4 1 2 1) with order:=27}]++rows) ms
  let facts : E.Facts := ⟨fun n => some ⟨1,0,{refund:=if n=4 then a else b}⟩,
    fun _ _ => some ⟨1,0,⟨some 1,some true⟩⟩⟩
  {i with base:={i.base with facts:=facts,awareness:=fun _ => some ⟨1,0,⟨some false,some false⟩⟩}}

def journal := Trials.pack [Trials.slow]
def mixed (ms : List Model.Recourse) :=
  couple (some false) (some true)
    [row 40 (.paid 2 4 2 1),row 50 (.paid 1 4 2 1)] ms
def paths := [Model.Recourse.mk 40 4 .repeatRegress,⟨50,7,.refund⟩]
def cross := mixed paths
def pairQuery (unit : Pair.Unit) := {Samples.both .literal with unit:=unit}
def testPair (i) (unit := Pair.Unit.each) (v := Reading.separate) :=
  cut v i journal (pairQuery unit)

def emptyBoth (ps : List Path) := (ps,[(false,(none : Option Path),false,0,0,Consequence.regular .unchosen),
  (true,none,false,0,0,Consequence.regular .unchosen)])
def twoDifferent : List Path × List (Bool × Option Path × Bool × Nat × Nat × Consequence) :=
  ([],[(false,some .repeatRegress,false,1,0,.retention),
       (true,some .refund,false,0,0,.regular .refund)])

theorem twoExpenses :
    testPair (couple (some false) (some true)) .each .shared=
      some (.certified,some [some [emptyBoth []]]) ∧
    testPair (couple (some false) (some true))=
      some (.certified,some [some [emptyBoth [.repeatRegress]]]) ∧
    testPair cross=some (prior,some [some [twoDifferent]]) ∧
    testPair cross .together=some (prior,some [some []]) ∧
    cut .separate cross (Trials.pack [Trials.fast]) (pairQuery .each)=some (prior,some [some []]) ∧
    testPair (mixed [⟨40,4,.repeatRegress⟩,⟨40,7,.refund⟩])=none := by
  repeat' first | apply And.intro | rfl

end Cases

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
