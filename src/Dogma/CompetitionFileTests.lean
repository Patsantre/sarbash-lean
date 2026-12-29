import Dogma.CompetitionFile
set_option autoImplicit false
namespace Dogma.Competition.Attach.Tests
open Replacement Book Cession.Bundle
def payment := initiativePayment 40
def interest : Satellite := {cover with term:={key:=55},kind:=.creditInterest,amount:=none}
def list : Inventory := ⟨payment.bond,payment.t.due,true,[interest,cover]⟩
def inspect (i : Inventory) (l : Limits := {}) :=
  (audit .quotation payment l details i).map fun p =>
    (p.predecessor,p.remaining,p.acquired.creditor,p.acquired.debtor,p.acquired.units,
      p.terms.due,p.terms.interestTerms,p.terms.security)
def onlyHere := {cover with term:={key:=77,contract:=some .retain}}
theorem links :
    inspect list=some (20,60,30,10,40,⟨8,9⟩,some 55,some 77) ∧
    inspect {list with complete:=false}=none ∧
    inspect {list with debt:={list.debt with source:=22}}=none ∧
    inspect {list with entries:=[interest,interest,cover]}=none ∧
    inspect {list with entries:=[interest]}=none ∧
    inspect {list with entries:=[cover]}=none ∧
    inspect {list with entries:=[{interest with holder:=30},cover]}=none ∧
    inspect {list with entries:=[{interest with kind:=.collateral},cover]}=none ∧
    inspect {list with entries:=[interest,{cover with since:=⟨9,2⟩}]}=none ∧
    inspect {list with entries:=[{interest with ended:=some ⟨9,1⟩},cover]}=none ∧
    inspect {list with due:=⟨9,1⟩}=none ∧
    inspect {list with entries:=[interest,onlyHere]}=none ∧
    inspect {list with entries:=[interest,onlyHere]} {agreementKeepsSecurity:=true}=
      some (20,60,30,10,40,⟨8,9⟩,some 55,none) := by
  repeat' first | apply And.intro | rfl

def other (law event : Bool) (p : Person) :=
  let e := Cession.Third.file payment 15
  let y := {e with cause:=.statute law event p 40}
  (Cession.change (Cession.Third.title payment {} details) y payment.act.time true).map
    fun s => (s.acquired.b.creditor,s.acquired.b.units)
theorem byLaw :
    other true true 30=some (30,40) ∧ other false true 30=none ∧
    other true false 30=none ∧ other true true 31=none ∧
    Cession.Third.test Cession.Third.refrain=none ∧
    issue .quotation Cession.Third.refrain {} details=none ∧
    Cession.Third.test payment=some (60,40,30) := by
  repeat' first | apply And.intro | rfl
end Dogma.Competition.Attach.Tests
