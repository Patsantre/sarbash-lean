import Dogma.InterestBill
set_option autoImplicit false
namespace Dogma.Interest.Bonds

def clean : File := {story deal 100 with events:=[]}
def period : Period := ⟨standard,clean,⟨1,5,2⟩,.agreed 1,10,1,22⟩
def next (n : Nat) := {Amount.event 91 2 n with time:=⟨2,2⟩}
def asFee (n : Nat) := {next n with what:={(next n).what with forKey:=22}}

def hundred := {period with divisor:=1}
def change := {period with file:={clean with agreement:=some Amount.first}}
def part := {period with file:={clean with events:=[Amount.event 88 1 40]}}

theorem twoDebts :
    issue period line = some (two period 100 10) ∧
    issue {period with feeId:=17} line = none ∧
    issue {period with rate:=.agreed 0} line = none ∧
    issue {period with divisor:=3} line = none ∧
    issue {period with file:={clean with events:=[Amount.event 88 1 100]}} line = none ∧
    issue {period with file:={clean with events:=[next 10]}} line = none ∧
    issue {period with file:={clean with c:={deal with contract:=.excludeFee}}} line = none ∧
    issue hundred line = some (two hundred 100 100) ∧
    (two hundred 100 100).capital.answer = (two hundred 100 100).charge.answer ∧
    (two hundred 100 100).capital.direct (next 10) = true ∧
    (two hundred 100 100).charge.direct (next 10) = false ∧
    (two hundred 100 100).charge.direct (asFee 10) = true ∧
    (two hundred 100 100).capital.direct (asFee 10) = false := by
  repeat' first | apply And.intro | rfl

theorem onePayment :
    pay period line (next 12) = some (two period 100 10,⟨0,0,98,0⟩) ∧
    pay change line (next 12) = some (two change 100 10,⟨0,10,88,0⟩) ∧
    pay period line (next 9) = some (two period 100 10,⟨0,1,100,0⟩) ∧
    pay period line (next 10) = some (two period 100 10,⟨0,0,100,0⟩) ∧
    pay period line (next 111) = some (two period 100 10,⟨0,0,0,0⟩) ∧
    pay period line (asFee 12) = none ∧
    pay period line (Amount.event 91 3 12) = none ∧
    pay part line (next 12) = some (two part 60 6,⟨0,0,54,0⟩) ∧
    pay part line {next 12 with uid:=88} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Interest.Bonds
