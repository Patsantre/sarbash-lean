import Dogma.PledgeCurrentTests
import Dogma.PledgeCorporation
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Company
open Obligations.StatutoryDebt
open Denial

namespace Check
open Trial
def union : Record :=
  ⟨41,⟨1,4⟩,.merger,.decided true ⟨1,6⟩,.single 4,⟨5,0⟩,true⟩
def conversion := {union with form:=.conversion}
def decision (x : Record) (who : Person) (n := 10) (size := Size.whole) :=
  (examine (currentOffer who n) x .atRefusal size ⟨2,2⟩).map fun u =>
    (u.title.debtor,u.title.units,u.why,u.claim.map (·.qty))
theorem turn :
    decision union 4=some (4,10,some .declinedAll,none) ∧
    decision union 0=some (4,10,none,some 5) ∧
    decision union 2=some (4,10,some .declinedAll,none) ∧
    decision union 2 5=some (4,10,none,some 5) ∧
    decision union 2 5 .alsoLiability=some (4,10,some .declinedOwn,none) ∧
    decision {union with form:=.accession} 4=some (4,10,some .declinedAll,none) ∧
    decision {union with form:=.division} 4=some (4,10,some .declinedAll,none) ∧
    decision {union with form:=.spinoff,allocation:=.single 0} 0=some (0,10,some .declinedAll,none) ∧
    decision conversion 4=some (0,10,none,some 5) ∧
    decision conversion 0=some (0,10,some .declinedAll,none) := by
  repeat' first | apply And.intro | rfl
theorem incomplete :
    decision {union with registration:=.pending} 4=none ∧
    caseAt (currentOffer 4) {union with registration:=.pending} ⟨2,2⟩=.error .evidence ∧
    decision {union with registration:=.decided false ⟨1,6⟩} 4=none ∧
    caseAt (currentOffer 4) {union with registration:=.decided false ⟨1,6⟩} ⟨2,2⟩=
      .ok ⟨.original,[⟨0,.unlimited⟩],none⟩ ∧
    decision {union with registration:=.decided true ⟨1,3⟩} 4=none ∧
    decision {union with form:=.division,allocation:=.unresolved} 4=none ∧
    decision {union with form:=.division,allocation:=.jointByLaw [4,5]} 4=none ∧
    decision {union with allocation:=.single 1} 4=none ∧
    decision {union with allocation:=.single 2} 4=none ∧
    decision {union with allocation:=.single 0} 4=none ∧
    decision {union with ordinary:=false} 4=none ∧
    decision {union with occurred:=⟨2,2⟩,registration:=.decided true ⟨2,2⟩} 4=none := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Personal.Transfer.Collateral.Damage.Current.Company
