import Dogma.PriorityPact
import Dogma.LoanExample
import Dogma.AmountBridge
set_option autoImplicit false
namespace Dogma.Amount.Pact.Trial

def paper (order : List (Kind × Kind)) : Item Term :=
  ⟨9,17,⟨1,1⟩,⟨loan 1000,2,1,order⟩⟩
def pay := event 2 2 600
def answers := casesAt (loan 1000) awarded pay
def condition := paper [(.body,.fee)]
def full := paper [(.body,.fee),(.costs,.body)]
def reversed := paper [(.body,.fee),(.fee,.body)]

theorem priority :
    answers .silent=[(.ordinary,⟨0,0,400,0⟩)] ∧
    (answers .uncertain).length=6 ∧
    answers (.actual condition)=[(.costsCapital,⟨0,300,100,0⟩),
      (.capitalFirst,⟨100,300,0,0⟩),(.capitalCharge,⟨200,200,0,0⟩)] ∧
    answers (.actual full)=[(.costsCapital,⟨0,300,100,0⟩)] ∧
    answers (.actual reversed)=[] := by
  repeat' first | apply And.intro | rfl

theorem attributed :
    answers (.actual {full with time:=⟨1,2⟩})=[] ∧
    answers (.actual {full with uid:=2})=[] ∧
    answers (.actual {full with what:={full.what with acceptedBy:=2}})=[] ∧
    answers (.actual {full with what:={full.what with loan:={loan 1000 with source:=3}}})=[] ∧
    casesAt (loan 1000) awarded {pay with what:={pay.what with recipient:=3}} .silent=[] ∧
    casesAt (loan 1000) awarded (event 2 2 1000) .silent=[] := by
  repeat' first | apply And.intro | rfl

def fees := {awarded with penalty:=5,defaultInterest:=7,loss:=8}
def remainder (n : Nat) := casesAt (loan 1020) fees (event 2 2 n) .silent

theorem afterCapital :
    remainder 999=[(.ordinary,⟨0,0,1,20⟩)] ∧
    remainder 1000=[(.ordinary,⟨0,0,0,20⟩)] ∧
    remainder 1001=[(.ordinary,⟨0,0,0,19⟩)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Amount.Pact.Trial
