import Dogma.PromiseSaleBill
import Dogma.BackingScheduleTests
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 15000
namespace Dogma.Personal.Volume.Bill.Tests
open Backing.Schedule.Tests
open Promise.Window
def sale : Backing.Schedule.Plan := {Backing.Schedule.Tests.price 60 with paid:=[]}
def terms := {names with guaranty:=test all}
def account : Award := ⟨100,10,20,10,5⟩
def judgment : Decree := ⟨1,0,11,27,7,1,⟨11,1⟩,⟨12,1⟩,account⟩
def facts : Findings := ⟨true,10,.no,.yes,20,true,30,5⟩
def run (j:=judgment) (f:=facts) (c:=terms) (p:=sale) (t:=Moment.mk 12 1) :=
  ruled p c j t f

theorem comparison :
    run judgment = some [⟨false,true,account,145⟩] ∧
    run judgment facts {terms with guaranty:=test debt}=some [⟨false,true,account,100⟩] ∧
    run judgment facts {terms with guaranty:=test sanction}=some [⟨false,true,account,30⟩] ∧
    run judgment facts {terms with guaranty:={test all with totalPaymentLimit:=some 40}}=
      some [⟨false,true,account,40⟩] ∧
    run judgment facts {terms with guaranty:={test debt with totalPaymentLimit:=some 40},spent:=11}=
      none ∧
    run judgment {facts with law:=.yes,pact:=.no}=some [⟨true,false,account,145⟩] := by
  repeat' first | apply And.intro | rfl

def alternative : Award := ⟨100,10,0,30,5⟩
theorem separate :
    gross account=gross alternative ∧
    run {judgment with sums:=alternative}=some [] ∧
    run judgment {facts with pact:=.no}=some [] ∧
    run {judgment with sums:=alternative} {facts with pact:=.no}=some [⟨false,false,alternative,145⟩] ∧
    possible terms.guaranty 0 100 {facts with pact:=.unknown}=
      [⟨false,false,alternative,145⟩,⟨false,true,account,145⟩] ∧
    run judgment {facts with pact:=.conflict}=some [] ∧
    run judgment {facts with creditDue:=false}=some [] ∧
    run judgment {facts with caused:=false}=some [] ∧
    run {judgment with sums:={account with rest:=30}}=some [] := by
  repeat' first | apply And.intro | rfl

def halfPaid := {sale with paid:=[Backing.Schedule.Tests.payment 10 ⟨10,2⟩]}
theorem changes :
    run {judgment with respondent:=2}=none ∧
    run {judgment with origin:=777}=none ∧
    run {judgment with filed:=judgment.issued}=none ∧
    run judgment facts terms sale ⟨12,0⟩=none ∧
    run judgment facts terms (Backing.Schedule.Tests.price 60)=none ∧
    run judgment facts terms {sale with paid:=[Backing.Schedule.Tests.payment 10 ⟨11,2⟩]}=none ∧
    run judgment facts terms halfPaid=some [] ∧
    run {judgment with sums:={account with price:=90}} facts terms halfPaid=
      some [⟨false,true,{account with price:=90},135⟩] := by
  repeat' first | apply And.intro | rfl
def guarantor (n : Nat) : Item Delivery := ⟨6,11,⟨10,3⟩,⟨100,2,1,.money 1,n⟩⟩
def limited := {terms with guaranty:={test debt with totalPaymentLimit:=some 40},spent:=11}
def priorSale := {sale with paid:=[guarantor 11]}
def smaller := {judgment with sums:={account with price:=89}}
def littleText : Backing.Schedule.Page :=
  {Backing.Schedule.Tests.page with terms:={sale.contract with price:=2},part:=1}
def two := {sale with contract:=littleText.terms,price:={sale.price with units:=2},part:=1,paid:=[Backing.Schedule.Tests.payment 1 ⟨5,1⟩],sellerCopy:=⟨1,littleText⟩,buyerCopy:=⟨0,littleText⟩}
def little := {judgment with sums:={account with price:=1}}
def sure := {terms with guaranty:={test debt with totalPaymentLimit:=some 2},spent:=1}

theorem accountPaid :
    run little facts sure two=none ∧
    run little facts {sure with spent:=0} two=some [⟨false,true,little.sums,1⟩] ∧
    run little facts sure {two with paid:=two.paid++[guarantor 1]}=none ∧
    run smaller facts limited priorSale=some [⟨false,true,smaller.sums,29⟩] ∧
    run judgment facts limited priorSale=some [] ∧
    run smaller facts {limited with spent:=0} priorSale=none ∧
    run smaller facts {limited with guaranty:={test debt with totalPaymentLimit:=some 10}} priorSale=none ∧
    run smaller facts limited {sale with paid:=[{guarantor 11 with time:=⟨10,1⟩}]}=none ∧
    run smaller facts limited {sale with paid:=[{guarantor 11 with what:={(guarantor 11).what with forKey:=7}}]}=none ∧
    run smaller facts limited {sale with paid:=[{guarantor 11 with what:={(guarantor 11).what with giver:=0}}]}=none ∧
    run smaller facts limited {sale with paid:=[guarantor 11,guarantor 11]}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Volume.Bill.Tests
