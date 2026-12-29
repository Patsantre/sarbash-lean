import Dogma.DirectAfterReturn
import Dogma.RegistrationBalanceTests

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace Dogma.Deposit.Returned.Registration.Direct.Tests
open Ledger Deposit.Trials Checks
def short : File :=
  let c := realty.context.visit.claim
  {realty with context := {realty.context with visit := {realty.context.visit with
    claim := {c with claim := {c.claim with units := 17}}}}}

def outstanding : Forgiveness.File :=
  ⟨⟨41,17,⟨8,5⟩,⟨7,20,10,false⟩⟩,none,⟨10,2⟩,[]⟩
def known := Service.notDelivered outstanding 17
def hasPaid (n : Nat) : Item Delivery := ⟨73,17,⟨8,4⟩,⟨7,10,20,.money 1,n⟩⟩
def refund : Step := ⟨8,17,⟨8,3⟩,⟨1,7,40,10,.paid .buyer (.money 1) 17⟩⟩
def title (i : Nat) : Step := ⟨9,17,⟨8,i⟩,⟨1,7,20,10,.title 80⟩⟩
def journal (p : List (Item Delivery)) (early := false) : Journal :=
  ⟨short,tender short,
   [⟨4,17,⟨7,2⟩,⟨1,7,10,40,.sent⟩⟩,⟨5,17,⟨8,1⟩,⟨1,7,10,40,.request 4⟩⟩] ++
   (if early then [title 2,refund] else [refund,title 7]),
   ⟨80,⟨7,3⟩,false,none⟩,false,p⟩

def sample (n : Nat) := journal [hasPaid n]

theorem repeat_case :
    inspect (file (sample 5) outstanding 17) endPay = none ∧
    calculate (sample 5) endPay known = some ⟨0,5,12,0⟩ ∧
    calculate (sample 17) endPay known = some ⟨0,17,0,0⟩ ∧
    calculate (sample 18) endPay known = some ⟨0,17,0,1⟩ ∧
    calculate (journal []) endPay known = some ⟨0,0,17,0⟩ ∧
    calculate (sample 5) endPay .noLetter = some ⟨0,5,12,0⟩ ∧
    calculate (sample 5) endPay .unknown = none ∧
    calculate (ofFile (entry 7)) endPay (.delivered letter 40) = some ⟨40,17,43,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem maturity :
    demand (sample 5) endPay known = none ∧
    demand (journal [hasPaid 5] true) endPay known = some 12 ∧
    demand (journal [hasPaid 17] true) endPay known = none ∧
    demand {journal [hasPaid 5] true with obstacle := true} endPay known = none ∧
    calculate {journal [hasPaid 5] true with obstacle := true} endPay known =
      some ⟨0,5,12,0⟩ := by
  repeat' first | apply And.intro | rfl

def tryPay (e : Item Delivery) := calculate (journal [e]) endPay known
theorem refused :
    tryPay {hasPaid 5 with time := ⟨8,2⟩} = none ∧
    tryPay {hasPaid 5 with time := ⟨8,3⟩} = none ∧
    tryPay {hasPaid 5 with time := ⟨8,5⟩} = none ∧
    tryPay {hasPaid 5 with uid := 8} = none ∧
    tryPay {hasPaid 5 with uid := 41} = none ∧
    tryPay {hasPaid 5 with what := {(hasPaid 5).what with recipient := 21}} = none ∧
    tryPay {hasPaid 5 with what := {(hasPaid 5).what with forKey := 8}} = none ∧
    calculate (sample 5) endPay (.notDelivered {outstanding with delivery := some ⟨8,6⟩} 17) = none ∧
    calculate (sample 5) endPay (.delivered outstanding 17) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Deposit.Returned.Registration.Direct.Tests
