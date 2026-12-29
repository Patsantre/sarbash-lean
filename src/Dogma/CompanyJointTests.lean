import Dogma.CompanyJoint
import Dogma.PledgeCompanyTests
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 18000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Company.Joint.Tests
open Check (union)
open Damage.Trial (currentOffer)
open Obligations.StatutoryDebt
def i := {currentOffer 4 with offer:=none}
def family (xs : List Person) := {union with form:=.division,allocation:=.jointByLaw xs}
def atTime (x : Record) :=
  (review i x ⟨2,2⟩).map fun p => (p.1.map Holder.person,p.2.map Promise.Suit.qty)
def branch (xs : List Person) := {(family xs) with form:=.spinoff}

theorem rows :
    atTime (family [4,5])=some ([4,5],some 5) ∧
    atTime (family [5,6,4])=some ([5,6,4],some 5) ∧
    atTime (branch [0,4])=some ([0,4],some 5) ∧
    atTime (branch [4,5])=none ∧
    atTime (family [0,4])=none ∧ atTime (family [2,4])=none ∧
    atTime (family [1,4])=none ∧ atTime (family [4,4])=none ∧
    atTime {union with form:=.division,allocation:=.unresolved}=none ∧
    atTime {family [4,5] with registration:=.pending}=none ∧
    atTime {family [4,5] with ordinary:=false}=none ∧
    review (currentOffer 4) (family [4,5]) ⟨2,2⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Collateral.Damage.Current.Company.Joint.Tests
