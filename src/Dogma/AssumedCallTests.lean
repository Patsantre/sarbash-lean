import Dogma.AssumedBundleTests
import Dogma.AssumedAcceleration
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 24000
namespace Dogma.Assumption.ScopeOfRight.Series
open Defence.Tests (file)
def speak : Call :=
  ⟨17,21,16,1,7,some (moment 3),⟨3,1⟩,.received (moment 4),moment 5,.immediate⟩
def first : Call :=
  ⟨17,21,16,1,6,some (moment 1),⟨1,1⟩,.received ⟨1,2⟩,moment 5,.immediate⟩
def late := {speak with recipient:=6}
def early (q : Call) (rs : List Rule:=[]) : Packet :=
  {caseFile rs with file:=file .release 100 10,call:=some q}
def ask (q : Call) (rs : List Rule:=[]) := (read (early q rs)).called.toOption
def right := some (payment 100)

theorem replace :
    (read (early speak)).principal=.ok none ∧
    ask speak=right ∧ ask first=right ∧ ask late=some none ∧
    ask {first with recipient:=7}=some none ∧
    ask {first with delivery:=.received (moment 2)}=some none ∧
    ask {first with recipient:=7,delivery:=.received (moment 2)}=right ∧
    ask {speak with trigger:=none}=some none ∧
    ask {speak with trigger:=some ⟨3,2⟩}=some none ∧
    ask {speak with trigger:=some ⟨3,1⟩}=right ∧
    ask {speak with delivery:=.notDelivered}=some none ∧
    ask {speak with proved:=moment 9}=none ∧
    ask {speak with allowance:=.calendarDays 4 (by decide)}=some none ∧
    ask {speak with debt:=22}=none ∧
    ask {speak with creditor:=2}=none := by
  repeat' first | apply And.intro | rfl

theorem reception :
    ask speak [shrink (.acceleration 16) 4 7]=some none ∧
    ask speak [shrink (.acceleration 16) 4 9]=none ∧
    ask speak [shrink (.acceleration 16) 5 7]=right ∧
    ask first [shrink (.acceleration 16) 2 7]=right ∧
    ask speak [shrink (.acceleration 17) 4 7]=right ∧
    ask speak [shrink (.interest 44) 4 9]=right ∧
    ask speak [shrink (.act 81) 4 7]=right ∧
    (read (early speak [shrink (.acceleration 16) 4 9])).act=.ok (payment 81) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.ScopeOfRight.Series
