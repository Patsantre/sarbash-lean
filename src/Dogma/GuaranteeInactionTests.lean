import Dogma.GuaranteeInaction
import Dogma.GuaranteeMaturityTests
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 20000
namespace Dogma.Guarantee.Pause.Inaction.Trial
def x := {Maturity.Trial.x with signs:=[]}
def pause : PauseRecord := ⟨10,5,8,3,⟨11,3⟩,7,.yes,.yes⟩
def t : Moment := ⟨18,4⟩
def e : Item Loss := ⟨13,5,⟨12,4⟩,⟨31,10,1,.money 1,20,6,some true⟩⟩
def f : Item Loss := ⟨14,5,⟨13,2⟩,⟨32,10,2,.money 1,11,3,some true⟩⟩
def run (y : Maturity.File) (g := e) (p := pause) := observed y p t g
def event := Docket.Example.event
def on := {x with signs:=[event]}
def no := some [0,0,0]
def yes := some [1,1,14]

theorem evidence :
    both x pause t e f=some (yes,some [1,2,8]) ∧
    both x pause t e {f with what:={f.what with incident:=31}}=none ∧
    both x pause t e {f with uid:=13}=none ∧
    run x=yes ∧ run on=no ∧ run {on with signs:=[{event with confirmed:=some true}]}=no ∧
    run {on with signs:=[{event with reasonable:=none}]}=some [3,0,0] ∧
    run {on with signs:=[{event with known:=⟨11,4⟩}]}=yes ∧
    run x {e with what:={e.what with causation:=none}}=some [2,0,0] ∧
    run x {e with what:={e.what with causation:=some false}}=no ∧
    run x {e with what:={e.what with credit:=20}}=some [1,1,0] := by
  repeat' first | apply And.intro | rfl

theorem timing :
    run x {e with time:=⟨11,2⟩}=none ∧ run x {e with time:=⟨18,5⟩}=none ∧
    run x e {pause with actual:=.no}=none ∧
    run x e {pause with inventory:=.unknown}=none ∧
    run {x with release:=some ⟨12,4⟩}=none ∧ run {x with release:=some ⟨12,5⟩}=yes ∧
    run {x with duration:=8} e {pause with days:=8}=none ∧
    run {x with paid:=[Ledger.money 17 12 3 8 100]}=none ∧
    run {x with paid:=[Ledger.money 17 12 3 8 40]}=yes ∧
    run x {e with what:={e.what with pause:=11}}=none ∧
    run x {e with what:={e.what with asset:=.money 2}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause.Inaction.Trial
