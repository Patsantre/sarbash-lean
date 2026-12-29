import Dogma.GuaranteeClosingNotice
import Dogma.GuaranteeClosingTests
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
namespace Dogma.Guarantee.End.Accord.Closing.Knowledge.Trial
open Closing.Trial (pay unbound atCut one clause)
open Window.Example (part last)
def x : File := atCut (pay unbound [part,last 1]) 15 9
def seen : Observation := ⟨5,3,⟨14,1⟩,.yes,.payment⟩
def y : Post := ⟨5,3,2,⟨14,3⟩,some ⟨14,4⟩,true,.fact⟩
def period (a : Moment) := some (Moment.mk a.day (a.pos+2))
def d : Docket := ⟨x,[seen],[y],.yes⟩
def check (a : Docket) (v := View.arrival) := assess .term a v period
def n := {d with records:=[]}
def core := {n with letters:=[]}
def duty := some (State.duty ⟨14,1⟩)
theorem conditions :
    observe .term {d with file:=atCut x 14 0}=some .stillOpen ∧
    observe .term {core with records:=[{seen with atTime:=⟨14,0⟩}]}=some .notShown ∧
    observe .term {core with records:=[{seen with reason:=.expiry}]}=some .notShown ∧
    observe .term {core with records:=[{seen with byWhom:=2}]}=some .notShown ∧
    observe .term {core with records:=[{seen with guarantee:=6}]}=some .notShown ∧
    observe .term {core with records:=[seen,{seen with byWhom:=2}]}=duty ∧
    observe .term {core with records:=[seen],file:=one}=some .notShown ∧
    observe .term {core with letters:=[y],file:=one}=some (.duty ⟨14,3⟩) ∧
    observe .term {core with letters:=[y],file:=clause one}=some .stillOpen := by
  repeat' first | apply And.intro | rfl

theorem read :
    observe .term d=duty ∧ check d .dispatch=some .onTime ∧ check d=some .late ∧
    check {d with records:=[{seen with atTime:=⟨14,3⟩},seen]}=some .late ∧
    check {d with letters:=[{y with recipient:=9}]}=some .missed ∧
    check {d with letters:=[{y with received:=none}]}=some .missed ∧
    check {d with file:=atCut x 14 3}=some .waiting ∧
    check {d with letters:=[{y with received:=some ⟨14,3⟩}]}=some .onTime ∧
    check {d with complete:=.unknown}=none := by
  repeat' first | apply And.intro | rfl

theorem sender :
    observe .term n=some (.duty ⟨14,3⟩) ∧
    observe .term {n with letters:=[{y with recipient:=9}]}=some (.duty ⟨14,3⟩) ∧
    check n=some .onTime ∧ check {n with letters:=[{y with recipient:=9}]}=some .missed ∧
    check {n with records:=[{seen with learned:=.unknown}]}=none ∧
    check {n with records:=[{seen with learned:=.unknown,reason:=.expiry}]}=some .onTime ∧
    check {n with letters:=[{y with aboutEnd:=false}]}=none ∧
    assess .term n .arrival (fun _ => none)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.End.Accord.Closing.Knowledge.Trial
