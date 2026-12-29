import Dogma.MoveRepaid
import Dogma.MovedVisitTests
set_option autoImplicit false
namespace Dogma.Venue.Increase.Tests
open Journey.Tests (home old)

def act : Item Move := ⟨51,17,home.date,home⟩
def later := {act with uid:=52}
def record : Statement :=
  ⟨53,17,⟨9,1⟩,⟨act,10,1,18,28,some act,some ⟨77,act⟩⟩⟩
def changedCause := {record with what:={record.what with increaseFrom:=some later}}
def other := {record with what:={record.what with change:=later,increaseFrom:=some later,extraDanger:=some ⟨77,later⟩}}
def pay (i a : Nat) : Item Refund :=
  ⟨i,17,⟨10,i⟩,⟨record,20,10,1,a⟩⟩
def six := pay 1 6
def four := pay 2 4
def endDay : Moment := ⟨10,9⟩
def amounts := rest record endDay

theorem separate :
    bill record endDay=some (20,10,10) ∧ peril record endDay=some (20,77) ∧
    Journey.assessed home endDay (qualify record) old=some (bill record endDay,peril record endDay) ∧
    bill record ⟨9,0⟩=none ∧ bill changedCause endDay=none ∧ peril changedCause endDay=some (20,77) ∧
    peril {record with what:={record.what with extraDanger:=some ⟨77,later⟩}} endDay=none ∧
    bill {record with what:={record.what with actualCost:=18}} endDay=none ∧
    bill {record with what:={record.what with incurredBy:=20}} endDay=none ∧
    bill other endDay=some (20,10,10) := by
  repeat' first | apply And.intro | rfl

theorem balance :
    amounts []=some 10 ∧ rest record ⟨10,1⟩ [six,four]=some 4 ∧
    amounts [six,four]=some 0 ∧ amounts [four,six]=none ∧
    amounts [pay 1 4,{four with uid:=1}]=none ∧ amounts [six,pay 2 5]=none ∧
    amounts [{six with time:=record.time}]=none ∧
    amounts [{six with uid:=act.uid}]=none ∧
    amounts [{six with what:={six.what with recipient:=11}}]=none ∧
    amounts [{six with what:={six.what with currency:=2}}]=none ∧
    amounts [{six with what:={six.what with account:=other}}]=none ∧
    rest other endDay [six]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Venue.Increase.Tests
