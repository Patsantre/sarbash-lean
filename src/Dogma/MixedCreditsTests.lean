import Dogma.MixedCredits
import Dogma.MixedDecisionTests
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Redress.Shared.Division.Money.Tests
open Division.Tests (q one shared quarter law contract)
open Shared.Trials (context broad)
open Fault.Trials (day)
def paid : Item Delivery := ⟨61,4,day 5,⟨8,2,3,.money 1,4⟩⟩
def rest : Item Delivery := ⟨62,4,day 8,⟨8,2,3,.money 1,3⟩⟩
def see (ys : Payments) (t:=day 8) (x:=q) :=
  collect context x quarter (only 2) t ys
def openBy (n : Nat) := [(one,shared,Figures.mk 2 n 0)]

theorem real :
    see []=openBy 6 ∧ see [paid]=openBy 2 ∧
    see [paid,rest] (day 7)=openBy 2 ∧
    see [paid,rest]=[(one,shared,⟨2,0,1⟩)] ∧
    see [paid,rest] (day 8) law=see [paid,rest] ∧
    see [paid,rest] (day 8) contract=see [paid,rest] ∧
    see [paid] (day 6)=[] ∧ see [paid,paid]=[] ∧
    see [paid,{rest with uid:=61}]=[] ∧
    see [paid,{rest with uid:=61}] (day 7)=openBy 2 ∧
    see [rest,paid]=[] ∧ see [{paid with time:=day 4}]=[] ∧
    see [{paid with time:=⟨4,1⟩}]=openBy 2 := by
  repeat' first | apply And.intro | rfl

def change (a : Delivery) := see [{paid with what:=a}]
theorem matched :
    change {paid.what with giver:=4}=openBy 6 ∧
    change {paid.what with recipient:=4}=openBy 6 ∧
    change {paid.what with object:=.money 2}=openBy 6 ∧
    change {paid.what with forKey:=7}=openBy 6 ∧
    see [{paid with deal:=5}]=openBy 6 ∧
    collect context law quarter (only 0) (day 8) [paid]=[] ∧
    collect broad law quarter (only 0) (day 8) [paid]=
      [(one,⟨.may,false,false⟩,⟨0,4,0⟩)] ∧
    collect broad q quarter (only 0) (day 8) [paid]=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Shared.Division.Money.Tests
