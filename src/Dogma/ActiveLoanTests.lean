import Dogma.ActiveLoan
import Dogma.LoanRegisterTests
set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.Active.Tests
open Checks

def now (position : Nat) (xs : List Entry) :=
  readAt {Checks.f with cut:=⟨1,position⟩} xs
def roles (position : Nat) (xs : List Entry) :=
  (now position xs).map fun s =>
    ((remaining s).map Bond.answer,s.confirm,reciprocalNow .performances s,reciprocalNow .allDuties s)
def forty : Demand := ⟨20,10,.doAct,.money 1,40⟩

theorem sequence :
    now 0 []=none ∧ now 1 []=some ⟨primary,80,false⟩ ∧
    roles 2 [first40]=some (some forty,true,false,true) ∧
    roles 3 [first40]=some (some forty,false,false,false) ∧
    roles 4 [first40,instead 10 40 5]=some (none,true,false,false) ∧
    roles 5 [first40,instead 10 40 5]=some (none,false,false,false) ∧
    roles 5 [first40,instead 10 39 5]=some (none,true,false,false) ∧
    roles 5 [first40,instead 11 40 5]=some (none,true,false,false) ∧
    roles 5 [first40,last40]=none := by
  repeat' first | apply And.intro | rfl

def change (p : Moment) (n : Nat) (v : Extent) :=
  readAt {Checks.f with deal:={Trial.start with
    terms:=some {stated with time:=p},issue:=Trial.out n},part:=v} []

theorem threshold :
    change ⟨1,1⟩ 80 .exactAmount=some ⟨primary,80,false⟩ ∧
    change ⟨1,2⟩ 80 .exactAmount=none ∧
    change ⟨1,1⟩ 40 .exactAmount=none ∧
    change ⟨1,1⟩ 40 .permittedPart=some ⟨{primary with units:=40},40,false⟩ ∧
    change ⟨1,1⟩ 81 .permittedPart=none ∧
    now 2 [{first40 with paid:=Trial.pay 2 81 2}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Bilateral.History.Papers.Active.Tests
