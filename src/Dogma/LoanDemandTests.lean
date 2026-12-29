import Dogma.LoanDemand
set_option autoImplicit false
namespace Dogma.Accelerate.LoanDemand.Test
open DemandTime Personal.Period

def loanFile : Bilateral.History.DealFile :=
  ⟨some ⟨9,2,⟨1,0⟩,⟨20,10,1,100⟩⟩,7,⟨5,2,⟨1,1⟩,⟨7,20,10,.money 1,100⟩⟩⟩
def incident : Item Defect := ⟨11,2,⟨3,0⟩,⟨7,.lost⟩⟩
def call := sent 7 3 10 (some 4)
def repaid (n : Nat) : Item Delivery := ⟨10,2,⟨2,3⟩,⟨7,10,20,.money 1,n⟩⟩
def sample : File := ⟨exampleLoan,loanFile,incident,call,[repaid 40]⟩
def replace (b : Bond) := {exampleLoan with terms:={exampleLoan.terms with claim:=b}}
def alien := {b with basis:=Ground.injury,conduct:=Dogma.Mode.abstain,object:=Object.work 4}
def time : Moment := ⟨5,0⟩
def amount (x : File) (u : Moment) (q : Nat) : Charge := ⟨debt x,x.paid,u,q⟩
def check (x : File) (v:=Applies.both) (q:=0) :=
  applyAt v .presentation x time (amount x call.time q)
def outcome (n : Nat) : Asked := ⟨⟨3,1⟩,20,10,60,n,⟨8,1⟩⟩
def inFault := {sample with loan:={exampleLoan with lenderResponsible:=true}}
def withInterest := {sample with loan:={exampleLoan with
  terms:={exampleLoan.terms with interestFreeLoan:=false}}}

theorem identity :
    earlier exampleLoan call incident time=true ∧
    earlier (replace alien) call incident time=false ∧
    earlier (replace {b with basis:=.injury}) call incident time=false ∧
    earlier (replace {b with object:=.work 1}) call incident time=false ∧
    earlier (replace {b with conduct:=.abstain}) call incident time=false ∧
    check sample=some (outcome 0) ∧
    check {sample with loan:=replace {b with object:=.money 2}}=none ∧
    check {sample with loan:=replace {b with units:=101}}=none ∧
    check {sample with file:={loanFile with terms:=none}}=none ∧
    check {sample with request:=sent 7 3 11 (some 4)}=none ∧
    check {sample with loan:={exampleLoan with contractExcludes:=true}}=none ∧
    check {sample with act:={incident with time:=⟨1,0⟩}}=none ∧
    check {sample with act:={incident with time:=⟨3,1⟩}}=none ∧
    check {sample with act:={incident with uid:=10}}=none ∧
    check {sample with paid:=[repaid 40,repaid 40]}=none ∧
    check {sample with paid:=[repaid 100]}=none := by
  repeat' first | apply And.intro | rfl

theorem alternatives :
    check inFault .both=none ∧ check inFault .worsening=some (outcome 0) ∧
    check {inFault with loan:={inFault.loan with worse:=true},act:={incident with what:=⟨7,.worse⟩}} .worsening=none ∧
    check {inFault with loan:={inFault.loan with obligationToSecure:=true,securityNotProvided:=true}} .both=none ∧
    check {inFault with loan:={inFault.loan with obligationToSecure:=true,securityNotProvided:=true},act:={incident with what:=⟨7,.absent⟩}} .both=some (outcome 0) ∧
    check sample .both 5=none ∧ check withInterest .both 5=some (outcome 5) ∧
    applyAt .both .receipt withInterest ⟨4,1⟩ (amount withInterest ⟨4,2⟩ 5)=none ∧
    applyAt .both .receipt withInterest ⟨4,2⟩ (amount withInterest ⟨4,2⟩ 5)=
      some {outcome 5 with whenAt:=⟨4,2⟩} ∧
    applyAt .both .receipt withInterest time (amount withInterest ⟨3,1⟩ 5)=none ∧
    applyAt .both .receipt withInterest time ⟨{b with creditor:=8},sample.paid,⟨4,2⟩,5⟩=none ∧
    applyAt .both .receipt withInterest time ⟨b,[],⟨4,2⟩,5⟩=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Accelerate.LoanDemand.Test
