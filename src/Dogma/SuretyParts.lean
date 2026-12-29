import Dogma.SuretyExceptions
import Dogma.SuretyTotal
set_option autoImplicit false
namespace Dogma.Personal.Papers
open Transfer


structure Parts where
  price : Nat
  previous : Nat
  penalty : Nat
  loss : Nat
  costs : Nat
  deriving Repr, DecidableEq

def Parts.total (p : Parts) := p.price+p.previous+p.penalty+p.loss+p.costs
def Parts.breakdown (p : Parts) : Breakdown :=
  ⟨p.price,p.previous,p.penalty+p.loss+p.costs⟩

def bound (f : Fund) (x : Volume.Claim) (p : Parts) :=
  let portion := Volume.slice x f.i.covers
  monetary f.primary.b && f.paid.delivery.what.object==f.primary.b.object &&
  decide (f.primary.b.units=Volume.value x Volume.all ∧ p.total=f.paid.attributed ∧
    p.price ≤ portion .principal ∧ p.previous ≤ portion .interest ∧
    p.penalty ≤ portion .penalty ∧ p.loss ≤ portion .damages ∧ p.costs ≤ portion .courtCosts)

end Dogma.Personal.Papers
