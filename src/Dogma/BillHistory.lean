import Dogma.InterestBondTrials
set_option autoImplicit false
namespace Dogma.Interest.Bonds

def earlierFee : Item Delivery := {asFee 10 with uid:=87,time:=⟨1,2⟩}
def priorPayment (e : Item Delivery) : Period :=
  {period with file:={clean with events:=[e]}}
def fromBill (k : Key) : Period :=
  {period with file:={clean with c:={deal with bond:={deal.bond with
    basis:=.derived k,source:=k}}}}

theorem billCollisions :
    (two period 100 10).charge.direct earlierFee=true ∧
    issue (priorPayment earlierFee) line=none ∧
    issue (priorPayment {earlierFee with what:={earlierFee.what with giver:=80}}) line=none ∧
    issue (fromBill 17) line=none ∧
    issue (fromBill 22) line=none ∧
    issue (fromBill 33) line=some (two (fromBill 33) 100 10) ∧
    issue (priorPayment (Amount.event 22 2 40)) line =
      some (two (priorPayment (Amount.event 22 2 40)) 60 6) ∧
    issue part line=some (two part 60 6) := by
  repeat' first | apply And.intro | rfl
end Dogma.Interest.Bonds
