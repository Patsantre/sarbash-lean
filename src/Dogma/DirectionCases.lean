import Dogma.DepositDirections
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Deposit.Directions
open Trials

def prospectAt (k b : Payee) (t : Moment) (r := Reading.author) :=
  prospect money (tender money) (splitPath money k) t r ⟨1,5,0,0⟩ b

def afterPay (k : Payee) (b s : Nat) (r := Reading.author) :=
  remaining money (tender money) (splitPath money k) ⟨8,3⟩ r ⟨1,5,b,s⟩

theorem notYet :
    prospectAt .seller .seller ⟨7,0⟩ = none ∧
    prospectAt .seller .seller ⟨7,1⟩ = some (20,.money 1,100,some 5) ∧
    prospectAt .seller .seller ⟨7,1⟩ .text = some (20,.money 1,100,none) ∧
    prospectAt .seller .buyer ⟨8,2⟩ .text = some (10,.money 1,100,some 5) ∧
    prospectAt .seller .seller ⟨8,2⟩ = some (20,.money 1,100,some 5) ∧
    prospectAt .buyer .seller ⟨8,2⟩ = prospectAt .seller .seller ⟨8,2⟩ ∧
    prospectAt .seller .buyer ⟨8,3⟩ = none ∧
    prospectAt .buyer .seller ⟨8,3⟩ = none ∧
    available money (tender money) [{right money with
      what:={(right money).what with account:=8}}] ⟨7,1⟩ .seller = false ∧
    prospect money (tender money) [right money] ⟨7,1⟩ .author ⟨8,5,0,0⟩ .seller = none := by
  repeat' first | apply And.intro | rfl

theorem alreadyPaid :
    afterPay .seller 0 2 = some (.seller,3) ∧ afterPay .seller 0 5 = some (.seller,0) ∧
    afterPay .seller 0 6 = none ∧ afterPay .seller 0 0 .text = none ∧
    afterPay .buyer 2 0 .text = some (.buyer,3) ∧ afterPay .buyer 2 0 = some (.buyer,3) ∧
    afterPay .seller 1 4 = none ∧ afterPay .buyer 1 4 = none ∧
    remaining money (tender money) (bothSides money) ⟨8,2⟩ .author ⟨1,5,0,0⟩ = none ∧
    remaining money (tender money) (splitPath money .buyer ++ [disburse money .seller 4])
      ⟨8,4⟩ .author ⟨1,5,0,0⟩ = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Directions
