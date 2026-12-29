import Dogma.RestoredAll

set_option autoImplicit false
namespace Dogma.One.History.RestoredAll.Tests
open Gain

def more : Item Delivery := ⟨6,7,⟨1,6⟩,⟨2,20,10,.money 1,4⟩⟩
def other : Item Delivery := ⟨4,8,⟨1,4⟩,⟨2,20,10,.money 1,25⟩⟩
def third : Item Delivery := ⟨5,7,⟨1,5⟩,⟨2,20,11,.money 1,70⟩⟩
def record : File :=
  ⟨7,10,20,.void,some true,[left,right,other,third,more],⟨1,6⟩⟩

theorem scope :
    initial record = some [restore left,restore right,restore more] ∧
    initial {record with cut:=⟨1,5⟩} = some [restore left,restore right] ∧
    initial {record with cut:=⟨1,1⟩} = some [] ∧
    initial {record with second:=30} = some [] ∧
    initial {record with d:=8} = some [restore other] ∧
    initial {record with first:=11} = some [restore third] ∧
    (restore more).creditor=20 ∧ (restore more).debtor=10 ∧
    (restore more).units=4 := by decide

theorem conditions :
    initial {record with status:=.invalidated} = some [restore left,restore right,restore more] ∧
    initial {record with status:=.contested} = none ∧
    initial {record with status:=.notEstablished} = none ∧
    initial {record with inKind:=none} = none ∧
    initial {record with inKind:=some false} = none ∧
    initial {record with events:=[left,right,right]} = none ∧
    initial {record with events:=[left,right,{more with uid:=3}]} = none ∧
    initial {record with events:=[left,more,right]} = none ∧
    initial {record with events:=[left,right,more,more],cut:=⟨1,5⟩} =
      some [restore left,restore right] := by decide
end Dogma.One.History.RestoredAll.Tests
