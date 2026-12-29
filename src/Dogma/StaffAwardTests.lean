import Dogma.StaffAward
import Dogma.StaffPathTests
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Redress.Actors.Tasks.Cause.Tests
open Tasks.Tests (debt ship pack owner roll action orders)
open Fault.Trials (day yes)
def breach : Incident := ⟨debt,day 5,.defective⟩
def missed := {breach with kind:=.missing}
def fact (e : Entry) (g:=Evidence.yes) (i:=breach) (d:=day 5) : Row :=
  ⟨e,some ⟨e,i,⟨d,g⟩⟩⟩
def x := fact ship
def y := fact pack
def blame (xs : List Row) (i:=breach) := Cause.decide .separate roll i (day 5) xs
def swap (e : Entry) := blame [{y with event:=e}]
def file := {Actors.Trials.fault with breach:=breach}
def receipt : Item Delivery := ⟨51,0,day 6,⟨6,10,20,.money 2,7⟩⟩
def run (xs : List Row) (ys : Money) (f:=file) :=
  (account .separate roll f (day 7) xs Actors.Trials.loss ys).map
    fun c => (c.credited,c.openAmount,c.extra)

theorem actBeforeLoss :
    accept .separate roll debt (day 3) pack=some .yes ∧
    blame [y]=.yes ∧ blame [x,y]=.yes ∧ blame [x,fact pack .no]=.yes ∧
    blame [fact pack .no]=.no ∧ blame [⟨pack,none⟩]=.unknown ∧
    blame [x,x]=.conflict ∧ blame [x,fact pack .conflict]=.conflict ∧
    blame [y] missed=.unknown ∧ blame [fact pack .yes missed] missed=.yes ∧
    blame [fact pack .yes breach (day 4)]=.unknown ∧
    blame [fact pack .yes breach ⟨5,1⟩]=.unknown ∧
    blame [y] {breach with event:=⟨5,1⟩}=.unknown ∧
    blame [y] {breach with debt:={debt with creditor:=22}}=.unknown ∧
    swap {pack with uid:=44}=.unknown ∧ swap {pack with time:=⟨3,1⟩}=.unknown ∧
    swap {pack with what:={pack.what with actor:=32}}=.unknown ∧
    swap {pack with time:=day 6}=.no := by
  repeat' first | apply And.intro | rfl

theorem oneBill :
    run [x,y] []=some (0,40,0) ∧ run [x] [receipt]=some (7,33,0) ∧
    run [x,y] [receipt]=some (7,33,0) ∧
    run [x,fact pack .no] [receipt]=some (7,33,0) ∧
    run [fact pack .yes missed] [receipt] {file with breach:=missed}=some (7,33,0) ∧
    run [y] [receipt] {file with breach:=missed}=none ∧
    run [x,y] [{receipt with what:={receipt.what with giver:=30}}]=some (0,40,0) ∧
    run [x,y] [{receipt with what:={receipt.what with recipient:=31}}]=some (0,40,0) ∧
    run [x,y] [{receipt with time:=day 5}]=none ∧
    run [x,y] [{receipt with uid:=42}]=none ∧ run [x,y] [receipt,receipt]=none ∧
    run [x,y] [receipt,{receipt with uid:=52,time:=day 7,what:={receipt.what with units:=39}}]=some (40,0,6) ∧
    run [x,y] [] {file with review:=⟨yes,yes⟩}=none ∧
    run [x,y] [] {file with wrongful:=⟨day 5,.no⟩}=none ∧
    person .separate roll breach (day 5) [x,y]=some 10 := by
  repeat' first | apply And.intro | rfl

def overlap (v : Scope) :=
  let a := {roll with jobs:=orders debt 20}
  (person v a breach (day 5) [fact owner],
   (damages v a file (day 7) [fact owner] Actors.Trials.loss).map Bond.units)
theorem role :
    overlap .separate=(none,none) ∧ overlap .jobRole=(some 10,some 40) := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Actors.Tasks.Cause.Tests
