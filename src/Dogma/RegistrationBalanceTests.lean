import Dogma.RegistrationBalance
set_option autoImplicit false
namespace Dogma.Deposit.Returned.Registration
open Mercy.Notice Ledger

set_option maxHeartbeats 2400000
namespace Checks
open Deposit.Trials Ledger.Tests

def letter := {normal with message:={normal.message with time:=⟨8,5⟩},delivery:=some ⟨8,6⟩}
def portion : Item Delivery := ⟨73,17,⟨11,1⟩,⟨7,10,20,.money 1,17⟩⟩
def endPay : Moment := ⟨11,1⟩
def entry (i : Nat) (paid : List (Item Delivery) := [portion]) : CaseFile :=
  ⟨realty,tender realty,timeAt i,contract false none,false,letter,40,paid⟩
def final43 : Option (Forgiveness.Finding × Sheet) :=
  some (.discharged ⟨8,6⟩,⟨40,17,43,0⟩)
def left60 : Option (Forgiveness.Finding × Sheet) :=
  some (.discharged ⟨8,6⟩,⟨40,0,60,0⟩)

theorem sameReturn :
    Residue.inspect (entry 4) endPay=final43 ∧ Residue.inspect (entry 7) endPay=none ∧
    inspect (entry 4 []) day=left60 ∧ inspect (entry 7 []) day=left60 ∧
    inspect (entry 4) endPay=final43 ∧ inspect (entry 7) endPay=final43 ∧
    price (entry 4) endPay=none ∧ price (entry 7) endPay=none ∧
    inspect (entry 2) endPay=final43 ∧ price (entry 2) endPay=some 43 := by
  repeat' first | apply And.intro | rfl

def shifted (n : Nat) := {portion with time:=⟨8,n⟩}

theorem dates :
    inspect (entry 3) endPay=none ∧ inspect (entry 5) endPay=none ∧
    inspect (entry 6) endPay=none ∧ inspect (entry 7 [shifted 7]) endPay=none ∧
    inspect (entry 7 [shifted 4]) endPay=final43 ∧
    inspect (entry 7 [shifted 2]) endPay=none ∧
    inspect (entry 7 [shifted 3]) endPay=none ∧
    inspect (entry 7 [shifted 6]) endPay=none := by
  repeat' first | apply And.intro | rfl

def noHand := {entry 7 with letter:={letter with delivery:=none}}

theorem evidence :
    inspect noHand endPay=none ∧
    inspect (entry 7 [{portion with uid:=9}]) endPay=none ∧
    inspect (entry 7 [{portion with what:={portion.what with recipient:=21}}]) endPay=none ∧
    inspect (entry 7 [portion,portion]) endPay=none ∧
    inspect (entry 7) day=none ∧
    inspect {entry 2 with obstacle:=true} endPay=final43 ∧
    price {entry 2 with obstacle:=true} endPay=none := by
  repeat' first | apply And.intro | rfl

end Checks
end Dogma.Deposit.Returned.Registration
