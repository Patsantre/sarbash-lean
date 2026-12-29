import Dogma.RefusalReceipt
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Personal.Refusal.Receipt.Tests
open Promise.Window (names)
def cash (n d uid : Nat) : Item Delivery := ⟨uid,11,⟨4,d⟩,⟨7,0,1,.money 1,n⟩⟩
def file (n : Nat) (by_ := 0) (more : List (Item Delivery) := []) : Run :=
  ⟨[cash 20 1 4],⟨⟨5,11,⟨4,2⟩,⟨7,by_,1,.money 1,n⟩⟩,true,false⟩,⟨5,1,⟨4,3⟩⟩,more,⟨4,5⟩⟩
def report (a : Run) :=
  (check names old 1 a).map fun z =>
    (z.tendered.request.map Promise.Suit.qty,z.cash.openAmount,z.ceased,z.against.map Promise.Suit.qty)
theorem refusals :
    report (file 50)=some (some 50,50,true,none) ∧
    report (file 50 2)=some (some 50,50,true,none) ∧
    report (file 50 0 [cash 10 4 6])=some (some 50,40,true,none) ∧
    report (file 49 2 [cash 10 4 6])=some (some 50,40,false,some 40) ∧
    report (file 50 3)=some (some 50,50,false,some 50) ∧
    report {file 50 with refusal:=⟨5,0,⟨4,3⟩⟩}=some (some 50,50,false,some 50) ∧
    report {file 50 with refusal:=⟨4,1,⟨4,3⟩⟩}=some (some 50,50,false,some 50) ∧
    report (file 50 2 [cash 10 4 5])=none ∧
    report {file 50 with initial:=[cash 70 1 4]}=none ∧
    report {file 50 with initial:=[cash 20 3 4]}=none ∧
    report {file 50 with refusal:=⟨5,1,⟨4,2⟩⟩}=none := by
  repeat' first | apply And.intro | rfl

def atTerm (a : Run) (later : Option Moment) (c := names) :=
  (check c {old with defaultAt:=later} 1 a).map fun z =>
    (z.tendered.request.map Promise.Suit.qty,z.cash.openAmount,z.ceased,z.against.map Promise.Suit.qty)
def nearly (n : Nat) := {file n 0 [cash 1 4 6] with initial:=[cash 68 1 4]}
def due := {file 70 with initial:=[]}

theorem noDefault :
    atTerm due none=some (none,70,true,none) ∧
    atTerm {due with offer:={due.offer with otherProper:=false}} none=some (none,70,false,none) ∧
    atTerm (nearly 2) none=some (none,1,true,none) ∧
    atTerm (nearly 1) none=some (none,1,false,none) ∧
    atTerm due none Promise.Window.expires=none ∧
    atTerm due none {names with spent:=100}=none := by
  repeat' first | apply And.intro | rfl

theorem afterDenial :
    atTerm (nearly 2) (some ⟨4,4⟩)=some (none,1,true,none) ∧
    atTerm (nearly 1) (some ⟨4,4⟩)=some (none,1,false,some 1) ∧
    atTerm {file 70 2 with initial:=[]} (some ⟨4,4⟩)=some (none,70,true,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Refusal.Receipt.Tests
