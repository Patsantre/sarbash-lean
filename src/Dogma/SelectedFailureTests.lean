import Dogma.SelectedFailure
import Dogma.BankPathTests
set_option autoImplicit false
namespace Dogma.Venue.Bank.Path.Tests

def crash : Item Failure := ⟨55,17,⟨3,2⟩,⟨100,main⟩⟩
def time : Moment := ⟨3,3⟩
def back (n : Nat) : Recovery := ⟨main,time,n⟩
def result (m : Item Failure) (q : Nat) := exposure path time (some m) (some (back q))

theorem actor :
    bearer h a=some 20 ∧ bearer (via [{a with chosenBy:=10}]) {a with chosenBy:=10}=none ∧
    bearer (via [{a with client:=22}]) {a with client:=22}=none ∧
    exposure path time none (some (back 0))=none ∧ exposure path time (some crash) none=none ∧
    result crash 0=some (20,100) ∧ result crash 30=some (20,70) ∧
    result crash 100=none ∧ result crash 101=none := by decide

theorem crisis :
    result {crash with time:=⟨2,5⟩} 0=none ∧ result {crash with time:=⟨3,4⟩} 0=none ∧
    result {crash with uid:=mid.uid} 0=none ∧ result {crash with what:=⟨200,main⟩} 0=none ∧
    result {crash with what:=⟨100,mid⟩} 0=none ∧
    result {crash with what:=⟨100,{main with what:={main.what with instruction:={order with uid:=19}}}⟩} 0=none ∧
    exposure path time (some crash) (some ⟨mid,time,0⟩)=none ∧
    exposure path time (some crash) (some ⟨main,endDay,0⟩)=none ∧
    exposure path endDay (some crash) (some ⟨main,endDay,0⟩)=none ∧
    exposure (record [mid,main]) endDay (some crash) (some ⟨main,endDay,0⟩)=some (20,100) := by decide

end Dogma.Venue.Bank.Path.Tests
