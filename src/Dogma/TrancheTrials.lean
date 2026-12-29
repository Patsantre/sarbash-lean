import Dogma.TranchePublic
import Dogma.LiveTrials
set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 26000000
namespace Dogma.Repeat.Slice.Trial
open Life Life.Ledger Revision Integrated Integrated.Tests Comparison Common.Series.Tests

def last := tick 5 (.paid 2 1 2 1)
def tender (i : Nat) := tick i (.paid 2 1 2 1)
def setoff (i : Nat) := tick i (.offsetApplied 2 1)
def repeatPay (i n : Nat) := tick i (.paid 4 1 2 n)
def due (n : Nat) (switched := false) :=
  [Repeat.Tests.Live.contract n]++
  (if switched then [setoff 3,tender 4] else [tender 3,setoff 4])++[last]
def notices (i : Nat) : Notice.File :=
  let t := Compare.A.atEvent (setoff i)
  {titles:=fun k => if k=18 then some ⟨2,1,⟨1,1⟩⟩ else none
   statements:=fun k => if k=8 then some ⟨18,2,1,some t,t,some true,some true,some true,some true,some true⟩ else none
   ref:=fun j => if j=i then some 8 else none}
def base (q : Nat) (switched := false) (limit := 2) :=
  Repeat.Tests.Live.form 3 (due limit switched++[repeatPay 6 q])
def data (q : Nat) (switched := false) (limit := 2) :=
  let i := base q switched limit
  {i with base:={i.base with offsets:=notices (if switched then 3 else 4)}}
def file (ids := [6]) := {agenda ids with discharge:=5}
def plain : Order := ⟨.uncoveredFirst,.uncoveredFirst⟩
def inverse : Order := ⟨.coveredFirst,.coveredFirst⟩
def byMoney : Order := ⟨.coveredFirst,.uncoveredFirst⟩

def values (i : Integrated.Request) (o : Order) (ids := [6]) :=
  ((Public.slices i strict (file ids) o).toOption.bind Except.toOption).bind Prod.snd

def chosen (i : Integrated.Request) (o : Order) (ids := [6]) :=
  (values i o ids).map fun a =>
    (a.ledger.repeated,a.verdict,a.ordered.last.1,a.ordered.securedMoney,a.ordered.state)

def twice : Integrated.Request :=
  let st := oneDay [] [⟨7,6,.refund⟩]
  let es := tick 1 .opened::(due 2++[repeatPay 6 1,tick 7 (.paid 1 4 2 1),repeatPay 8 1])
  let x := {st with raw:={st.raw with terms:={st.raw.terms with principal:=3},events:=es}}
  recorded ⟨x,early {refund:=some true,surety:=some true},notices 4⟩

theorem noReference :
    Notice.check (base 2).input.story (base 2).input.offsets=.error (.missing 4 .reference) ∧
    chosen (base 2) plain=none ∧
    Notice.check (data 2).input.story (data 2).input.offsets=.ok () := by
  repeat' first | apply And.intro | rfl

theorem counter :
    Repeat.Tests.Live.summary (data 2) 5=some (true,true,.live 1) ∧
    read (data 2) (file [6])=some (.ok [([6],[.unchosen],[.refund,.repeatRegress])]) ∧
    chosen (data 1) plain=some (1,.all,1,1,.fits 0) ∧
    chosen (data 2) plain=some (2,.someOnly,1,1,.exceeds 1) ∧
    chosen (data 2) inverse=some (2,.someOnly,0,1,.noFinal) ∧
    chosen (data 2) byMoney=some (2,.someOnly,1,2,.fits 0) ∧
    chosen (data 2 true) plain=some (2,.someOnly,1,2,.fits 0) ∧
    chosen (data 2 false 3) inverse=some (2,.all,1,2,.fits 0) ∧
    chosen (data 1 false 0) plain=none := by
  repeat' first | apply And.intro | rfl

theorem noRecycling :
    chosen twice plain [6,8]=some (2,.someOnly,1,1,.exceeds 1) ∧
    chosen twice byMoney [6,8]=some (2,.someOnly,1,2,.fits 0) ∧
    chosen twice plain [8]=none ∧ chosen twice plain [8,6]=none ∧
    chosen twice plain [6,6]=none := by
  repeat' first | apply And.intro | rfl

theorem witnesses :
    (values (data 2) plain).map (fun f => (f.low,f.high))=
      some (⟨[(0,3),(1,4)],(1,5),1,.exceeds 1⟩,⟨[(1,3),(0,4)],(1,5),2,.fits 0⟩) ∧
    (values twice plain [6,8]).map (fun f => f.ledger.charges)=some [(6,1),(8,1)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Slice.Trial
