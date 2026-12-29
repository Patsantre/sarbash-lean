import Dogma.CashFractionTests
set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Cash.Check
open Contract
open Contract.Tests (allThree beforePay mark)
open Fraction.Tests (sample)
open Trials (paid issue)

def ifOther : Deed :=
  {beforePay with payer:=11,terms:=.price [(10,500),(11,300),(12,400)]}
def otherFile : File :=
  {trio with group:={trio.group with payers:=⟨14,[15]⟩},face:=1200}
def mismatch : Deed := {ifOther with duty:=otherFile,payer:=14,terms:=.price [(14,500),(15,700)]}
def sameDeal (d : Deed) := [mark d 14,mark d 15]
def check (d : Deed) :=
  let xs := sameDeal d
  (textInForce sample xs d,clash sample xs d,inspect sample .yes xs)
def operates (d : Deed) := inspect sample .yes (allThree d)

theorem scope :
    operates ifOther=some ⟨⟨1200,3⟩,[11,12],⟨1200,3⟩,⟨2400,3⟩⟩ ∧
    textInForce sample (allThree ifOther) ifOther=false ∧
    Contract.inside sample.b issue paid ifOther (allThree ifOther) .yes=some .outsideSingle ∧
    operates {ifOther with payer:=10}=none ∧
    inspect sample .yes (allThree ifOther++allThree beforePay)=none ∧
    check mismatch=(false,true,none) ∧
    check {mismatch with duty:={otherFile with key:=9}}=(false,false,operates ifOther) ∧
    check {mismatch with duty:={otherFile with deal:=19}}=(false,false,operates ifOther) := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.ShareBack.Fraction.Cash.Check
