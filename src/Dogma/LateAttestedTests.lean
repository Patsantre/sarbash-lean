import Dogma.LateSameFacts
import Dogma.LateCausalTests
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 27000
namespace Dogma.Redress.Delay.Priority.Trial
open Need.Tests (stamp d due story item)
open Fault.Trials (day)
def stranger := {causal with why:=.receipt d 77 {item with what:={item.what with giver:=99}}}
def absent := {causal with letter:=none}
def lapse (n : Nat) : Fault.File :=
  let k := stamp 5
  ⟨Fault.Trials.info false,⟨due.debt,stamp n,.missing⟩,⟨k,.yes⟩,none,
    ⟨⟨k,.no⟩,⟨k,.no⟩⟩,[],some (stamp 8)⟩
def money : Loss := ⟨37,4,6,6,2,stamp 4,true,1,40⟩
def payment (x : Need.History) (v:=Scope.attached) (p:=2) (n:=2) :=
  (claim v x (atPoint x (stamp p)) (lapse n) (stamp 9) money).map Bond.units
def onlyTitle (x : Need.History) :=
  (pay .attached x.plan (Need.title x) (atPoint x (stamp 2)).fromDelay (lapse 2) (stamp 9) money).map Bond.units

theorem recovery :
    payment causal=some 40 ∧ payment causal .autonomous=some 40 ∧
    payment absent=none ∧ payment absent .autonomous=some 40 ∧
    onlyTitle stranger=some 40 ∧ out stranger=excluded ∧ payment stranger=none ∧
    payment stranger .autonomous=none ∧ payment atPurchase=none ∧
    payment atPurchase .attached 1 1=some 40 ∧ payment causal .attached 2 1=none ∧
    payment {causal with connection:=.unknown}=none ∧
    payment {causal with connection:=.conflict}=none := by
  repeat' first | apply And.intro | rfl

theorem compareDates :
    Need.Tests.right story (stamp 9)=(true,true,false) ∧
    out story (stamp 3)=excluded ∧ out story (stamp 2)=accepted ∧
    read story (fromFacts story) (stamp 9)=.yes ∧
    Need.Tests.right causal (stamp 9)=(false,false,false) ∧
    out causal (stamp 2)=accepted ∧ out causal (stamp 3)=excluded ∧
    during causal (stamp 3)=false ∧ during story (stamp 3)=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Delay.Priority.Trial
