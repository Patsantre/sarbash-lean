import Dogma.PledgeFirstDenial
import Dogma.PledgeTenderTests
set_option autoImplicit false
set_option maxHeartbeats 9200000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender

namespace Check
open Trial
def dispute (wrongPerson wrongOffer reversed : Bool) :=
  let i := caseAt 4 6 ⟨2,3⟩
  let k := i.file.payment.primary.b.creditor
  {i with offer:=i.offer.map fun o : Offer =>
    let id := o.request.offered.uid
    let early := Refusal.Denial.mk (if wrongOffer then id+1 else id)
      (if wrongPerson then k+1 else k) ⟨2,2⟩
    let last := Refusal.Denial.mk id k ⟨2,4⟩
    {o with denials:=if reversed then [last,early] else [early,last]}}
def decideDispute (d : Duration) (stranger number reversed : Bool) :=
  (compareDuration .start Lost.law (dispute stranger number reversed)
    (.death heirs) .atRefusal .beforeRefusal ⟨[],[]⟩ d).map summary

theorem firstOrStanding :
    decideDispute .standing false false false=two (off 4) (off 4) ∧
    decideDispute .firstReply false false false=two (on_ 4) (on_ 4) ∧
    decideDispute .firstReply false false true=two (on_ 4) (on_ 4) ∧
    decideDispute .firstReply true false false=two (off 4) (off 4) ∧
    decideDispute .firstReply false true false=two (off 4) (off 4) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem earlierThanLoss :
    run (caseAt 5 6 ⟨3,0⟩) .beforeOffer 1=some (face,.declined .declinedOwn) ∧
    run (caseAt 5 6 ⟨3,0⟩) .throughRefusal 1=some (face,.declined .declinedOwn) ∧
    run (caseAt 4 6 ⟨3,0⟩) .throughRefusal 1=some (none,.missing) ∧
    run (caseAt 9 6 ⟨3,0⟩) .throughRefusal 1=all_ ∧
    run (caseAt 4 6 ⟨2,0⟩) .throughRefusal 1=some (none,.missing) ∧
    run (caseAt 3 6) .beforeOffer 6=two (off 3) (on_ 0) ∧
    run (caseAt 4 6) .beforeOffer 6=all_ ∧
    run (caseAt 5 6) .beforeOffer 6=two (on_ 3) (on_ 0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Check
end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
