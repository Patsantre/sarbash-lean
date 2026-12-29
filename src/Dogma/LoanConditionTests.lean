import Dogma.LoanCondition

set_option autoImplicit false
namespace Dogma.Conditions.Loan.Trials
open Interest.Deferred (RateSpan)
def base : Text := ⟨⟨1,7,6,.agreement,10,20,.doAct,.money 1,80⟩,2,5,15,true,true⟩
def publication (n : Nat) : RateSpan := ⟨.refinancing,5,9,n⟩
def loan (a : Text) (n : Nat) : File :=
  ⟨a,[(10,a),(20,a)],[⟨.refinancing,1,5,10⟩,publication n],true,true,100⟩
def signedLoan := loan base 7
def constantRate := {base with track:=false}
def noCharge := {base with onLoss:=false}

theorem fractions :
    change signedLoan 4=none ∧
    change signedLoan 5=some ⟨105,10⟩ ∧
    (change signedLoan 5).bind (fun s => s.exact 1)=none ∧
    (change signedLoan 5).bind (fun s => s.exact 2)=some 21 ∧
    (change (loan base 8) 5).bind (fun s => s.exact 1)=some 12 ∧
    change (loan base 10) 5=none ∧ change (loan base 11) 5=none ∧
    change {signedLoan with list:=signedLoan.list++[publication 8]} 5=none ∧
    change {signedLoan with list:=[⟨.refinancing,1,5,10⟩,{publication 7 with kind:=.other}]} 5=none ∧
    change (loan constantRate 7) 5=none ∧
    change {signedLoan with signatures:=[(10,base),(20,constantRate)]} 5=none := by
  repeat' first | apply And.intro | rfl

theorem separate :
    change signedLoan 5=change (loan noCharge 7) 5 ∧
    acceleration signedLoan 1 100=none ∧
    acceleration signedLoan 2 100=some .excluded ∧
    acceleration signedLoan 5 80=some .excluded ∧
    acceleration {signedLoan with citizen:=false} 5 80=some .outside ∧
    acceleration {signedLoan with mortgage:=false} 5 80=some .outside ∧
    acceleration (loan noCharge 7) 5 80=some .noClause ∧
    acceleration {signedLoan with signatures:=[(10,base),(20,noCharge)]} 5 80=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Conditions.Loan.Trials
