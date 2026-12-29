import Dogma.EarlyLoan
import Dogma.LoanDemandTests
set_option autoImplicit false
namespace Dogma.Early.Repayment.Tests
open Accelerate.LoanDemand.Test

def returnOf (n : Nat) : Tender.File :=
  ⟨citizen,true,⟨citizen.claim,⟨8,1⟩,[⟨.term,2⟩],Tender.Tests.free⟩,
    [repaid 40],true,⟨12,2,⟨6,2⟩,⟨7,10,20,.money 1,n⟩⟩,2⟩
def acceptance (n : Nat) : Item Tender.Message :=
  ⟨13,2,⟨6,3⟩,⟨citizen.claim,20,10,(returnOf n).proposed,.accepted⟩⟩
def early (b : Bilateral.History.DealFile) (f : Tender.File) (n : Nat) :=
  (closing b f ⟨7,0⟩ (acceptance n)).map fun y =>
    (y.base.creditor,y.prior.openAmount,y.after.openAmount,y.after.credited)
def full := returnOf 60
def regular := {full with context:=loan}
def withFee := {full with context:={citizen with interestFreeLoan:=false}}
def caller := {Accelerate.exampleLoan with terms:=citizen,lost:=false}

theorem controls :
    early loanFile full 60=some (20,60,0,100) ∧
    early loanFile (returnOf 50) 50=some (20,60,10,90) ∧
    early loanFile (returnOf 61) 61=none ∧ early loanFile withFee 60=none ∧
    early {loanFile with terms:=none} full 60=none ∧
    early {loanFile with issue:={loanFile.issue with uid:=22}} full 60=none ∧
    early {loanFile with issue:={loanFile.issue with time:=⟨6,3⟩}} full 60=none ∧
    early {loanFile with issue:={loanFile.issue with
      what:={loanFile.issue.what with object:=.money 2}}} full 60=none ∧
    early {loanFile with issue:={loanFile.issue with
      what:={loanFile.issue.what with recipient:=11}}} full 60=none ∧
    early loanFile {full with prior:=[{repaid 40 with uid:=13}]} 60=none ∧
    closing loanFile full ⟨6,2⟩ (acceptance 60)=none ∧
    Tender.reply full ⟨6,3⟩ (acceptance 60)=some 0 := by
  repeat' first | apply And.intro | rfl

theorem separateRights :
    Tender.required .both .illustration full=true ∧
    Tender.required .both .illustration regular=false ∧
    Tender.required .both .exception regular=true ∧
    Tender.mayTake regular=true ∧ early loanFile regular 60=some (20,60,0,100) ∧
    Accelerate.lender caller=false ∧
    Accelerate.lender {caller with lost:=true}=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Early.Repayment.Tests
