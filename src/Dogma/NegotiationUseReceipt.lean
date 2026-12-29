import Dogma.NegotiationInterestTests




set_option autoImplicit false
namespace Dogma.Faith.Negotiations.PriceUse.Audit
open SignatureUse (realized Realized realized_iff)
def addressed (x : Input) (to coin : Key) (e : Item Delivery) :=
  realized x.file && x.file.reading.any (fun y => y.act.time.earlier e.time && y.act.uid != e.uid) &&
  (Interest.seen x.file).all (fun a => a.uid != e.uid) && e.deal==x.file.c.deal &&
  e.what.forKey==x.file.offer.uid && e.what.giver==x.file.c.right &&
  e.what.recipient==to && to != x.file.c.right && e.what.object==.money coin &&
  e.what.units==x.price.claimed && decide (0<e.what.units) && e.time.through x.file.cut
def paid (x : Input) (to coin : Key) :=
  x.payment.any (addressed x to coin)
theorem detail (x to coin) : paid x to coin=true ↔
    ∃ e, x.payment=some e ∧ Realized x.file ∧
      (∃ y, x.file.reading=some y ∧ y.act.time.earlier e.time=true ∧ y.act.uid≠e.uid) ∧
      (∀ a ∈ Interest.seen x.file, a.uid≠e.uid) ∧ e.deal=x.file.c.deal ∧
      e.what.forKey=x.file.offer.uid ∧ e.what.giver=x.file.c.right ∧
      e.what.recipient=to ∧ to≠x.file.c.right ∧ e.what.object=.money coin ∧
      e.what.units=x.price.claimed ∧ 0<e.what.units ∧ e.time.through x.file.cut=true := by
  cases p : x.payment <;> cases q : x.file.reading <;>
    simp [paid,addressed,Option.any,p,q,realized_iff,List.all_eq_true,and_assoc]
theorem funds (x to coin) (h : paid x to coin=true) :
    receipt x=some (to,x.price.claimed) := by
  obtain ⟨e,p,_,_,_,d,_,_,u,_,k,n,g,c⟩ := (detail ..).mp h
  exact (receipt_iff ..).mpr ⟨e,coin,p,k,d,c,g,u,n⟩
theorem apart (x s pay legal) :
    evaluate {x with payment:=pay,permitted:=legal} s=evaluate x s := rfl
open Tests (via33 for33 money)
theorem change :
    paid via33 33 1=true ∧ paid for33 33 1=true ∧
    paid via33 11 1=false ∧ paid via33 33 2=false ∧
    receipt {via33 with payment:=some {money with what:={money.what with giver:=11}}}=
      some (33,120) ∧
    paid {via33 with payment:=some {money with what:={money.what with giver:=11}}} 33 1=false ∧
    paid {via33 with payment:=some {money with time:=⟨3,1⟩}} 33 1=false ∧
    paid {via33 with payment:=some {money with uid:=104}} 33 1=false ∧
    paid {via33 with payment:=some {money with what:={money.what with units:=119}}} 33 1=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Faith.Negotiations.PriceUse.Audit
