import Dogma.Outstanding
import Dogma.Sale


set_option autoImplicit false
namespace Dogma.Sale.Price
open Outstanding

def review (d : DealFile) (r : Request) := do
  let report ← run d
  let answer ← check (fee d.terms) d.atTime d.events r
  return (report,answer)

theorem right (d r v) : review d r=some (v,true) ↔
    Result d v ∧ Current (fee d.terms) d.atTime d.events r := by
  rw [← sale_iff, ← current_iff]
  cases a : run d <;> cases b : check (fee d.terms) d.atTime d.events r <;>
    simp [review,a,b]

theorem identity (d r v) (ok : review d r=some (v,true)) :
    0<r.body.quantity ∧ r.body.quantity = v.payment.openAmount ∧
    (∀ e ∈ d.events, e.deal=d.terms.deal →
      d.terms.concluded.earlier e.time=true ∧ e.uid≠d.terms.origin) := by
  obtain ⟨⟨scope,_,m,_,got,_,bal,_⟩,_,_,_,_,_,_,pos,_,_,_,_,n,alsoGot,paid⟩ := (right ..).mp ok
  have timing := scope.2.2.2.2.2.2.2
  rw [← received_iff] at got alsoGot
  change d.terms.price = n + r.body.quantity at paid
  unfold Balances at bal
  exact ⟨pos,by omega,timing⟩

theorem nothing (d r v) (zero : v.payment.openAmount=0) :
    review d r ≠ some (v,true) := by
  intro ok
  obtain ⟨p,z,_⟩ := identity _ _ _ ok
  omega

def partialPay := {pay with what:={pay.what with units:=3}}
def answer (es : List (Item Delivery)) (q : Nat) :=
  (review (exampleFile es) (call q)).map fun z => (z.1.payment.openAmount,z.2)
theorem cases :
    answer [give] 5 = some (5,true) ∧
    answer [give,partialPay] 2 = some (2,true) ∧
    answer [give,partialPay] 5 = some (2,false) ∧
    answer [pay] 1 = some (0,false) ∧
    answer [{partialPay with time:=⟨1,0⟩}] 2 = none ∧
    answer [{partialPay with uid:=terms.origin}] 2 = none := by decide
end Dogma.Sale.Price
