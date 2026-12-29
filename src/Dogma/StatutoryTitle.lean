import Dogma.ForcedTitle
set_option autoImplicit false
namespace Dogma.Cession.Ban

theorem exempt (v u r e t b other) (law : transaction e.cause=false)
    (matchSale : b.sale=procedure e.cause) :
    resolved v u r e t b=(if confirmed r e t b then some Treatment.noDeal else none) ∧
    outcome v u r e t b other=change r e t other := by
  simp [resolved,outcome,reviewBasis,law,Treatment.defeated,matchSale]

theorem specific (v u r e t b z)
    (h : resolved v u r e t b=some z) (g : z.ground=some true) :
    (∃ a, e.cause=.agreement a) ∨ (∃ s m k n, e.cause=.auction s m k n) := by
  unfold resolved at h
  split at h
  · cases h
    cases h : e.cause <;> simp [reviewBasis,h,transaction,Treatment.ground] at g ⊢
  · contradiction

theorem reported (v u r e t b other s)
    (h : outcome v u r e t b other=some s)
    (k : transaction e.cause=false) :
    resolved v u r e t b=some Treatment.noDeal := by
  simpa [reviewBasis,k] using (hasReport v u r e t b other s h).1

namespace Trials
open Cession.Trials
def complaint := ban ⟨false,true⟩ suit
def result (z : Basis) := resolved .systematic .listed goods (event z) today complaint
def valid (z : Basis) (other := true) :=
  outcome .systematic .listed goods (event z) today complaint other

theorem statutory :
    (result (deal true true)).bind Treatment.ground=some true ∧
    valid (deal true true)=none ∧
    result (.inheritance 6 true)=some .noDeal ∧
    result (.inheritance 6 false)=none ∧
    result (.reorganization 6 true 7)=some .noDeal ∧
    result (.court true true 6 7)=some .noDeal ∧
    result (.statute true true 6 40)=some .noDeal ∧
    valid (.inheritance 6 true)=some (splitAt goods m 100) ∧
    valid (.inheritance 6 false)=none ∧ valid (.inheritance 6 true) false=none ∧
    valid (.court true true 6 7)=some (splitAt goods m 100) ∧
    valid (.court true false 6 7)=none ∧
    valid (.statute true true 6 40)=some (splitAt goods m 40) ∧
    valid (.statute true false 6 40)=none ∧
    valid (.reorganization 6 true 7)=some (splitAt goods m 100) ∧
    valid (.reorganization 6 true 17)=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Cession.Ban
