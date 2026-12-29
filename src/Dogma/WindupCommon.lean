import Dogma.WindupOrderTests



set_option autoImplicit false
namespace Dogma.Windup.Common
open Order (Estate given requested)

def free (e : Estate) (capital : Nat) :=
  {e with property:={e.property with cash:=e.property.cash-capital}}

def separate (e : Estate) (p : Fund.Plan) (xs : List (Item Delivery)) :=
  let d := p.opening.obligation
  e.entry==p.opening.entry && e.unit==p.currency &&
  d.deal==e.property.transfer.deal && d.key != e.property.transfer.what.forKey &&
  p.keyReserve != e.property.transfer.what.forKey &&
  (e.claims.all fun q => q.obligation.key != d.key && q.obligation.key != p.keyReserve) &&
  Many.distinct ((Order.events e ++ xs).map Item.uid) &&
  Many.distinct ((Order.events e ++ xs).map Item.time) &&
  xs.all fun x => !(Fund.capital p).direct x || x.time.earlier e.property.transfer.time

def assess (e : Estate) (p : Fund.Plan) (xs : List (Item Delivery)) (c s : Moment) (extra : Nat) :=
  (Fund.funded p c s xs extra).bind fun z =>
    let r := z.ledger.reserved
    if separate e p xs && r==Fund.target p && decide (r≤e.property.cash) &&
      Order.ready (free e r) then some z else none

theorem exact (e p xs c s extra z) :
    assess e p xs c s extra=some z ↔ Fund.run p c s xs=some z.ledger ∧
    Fund.Accounts z extra ∧ separate e p xs=true ∧ z.ledger.reserved=Fund.target p ∧
    z.ledger.reserved≤e.property.cash ∧ Order.ready (free e z.ledger.reserved)=true := by
  simp [assess,Option.bind_eq_some,Fund.financing,and_assoc]
  constructor
  · rintro ⟨a,g,w,u,v,j,k,rfl⟩
    exact ⟨g,w,u,v,j,k⟩
  rintro ⟨g,w,u,v,j,k⟩
  exact ⟨z,g,w,u,v,j,k,rfl⟩

theorem oneBalance (e p xs c s extra z) (h : assess e p xs c s extra=some z) :
    e.entry=p.opening.entry ∧ e.unit=p.currency ∧
    Received (Fund.capital p) c xs z.ledger.reserved ∧
    Received (Fund.service p) c xs z.ledger.used ∧
    given e.claims+z.ledger.reserved+e.property.transfer.what.units=e.property.cash ∧
    z.fromReserve+z.reserveLeft=z.ledger.reserved ∧ z.fromOther+z.otherLeft=extra ∧
    z.fromReserve+z.fromOther=z.ledger.used := by
  obtain ⟨r,a,k,_,m,b⟩ := (exact ..).mp h
  obtain ⟨_,_,_,_,w,_⟩ := Order.account _ b
  dsimp only [free] at w
  have bal : given e.claims+z.ledger.reserved+e.property.transfer.what.units=e.property.cash := by omega
  simp only [separate,Bool.and_eq_true,beq_iff_eq,and_assoc] at k
  obtain ⟨_,_,n,l,o,y,_,_,g⟩ := (Fund.computed ..).mp r
  exact ⟨k.1,k.2.1,by rw [←g];exact o,by rw [←g];exact y,bal,a.1,a.2.1,a.2.2.1⟩

theorem first (e p xs c s extra z) (h : assess e p xs c s extra=some z) :
    (∀ q ∈ e.claims, ∀ x ∈ q.settled,x.time.earlier e.property.transfer.time=true) ∧
    (∀ x ∈ xs, Qualifies (Fund.capital p) x → x.time.earlier e.property.transfer.time=true) ∧
    Many.Distinct ((Order.events e ++ xs).map Item.uid) ∧
    Many.Distinct ((Order.events e ++ xs).map Item.time) := by
  obtain ⟨_,_,g,_,_,v⟩ := (exact ..).mp h
  simp only [separate,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Many.distinct_iff,and_assoc] at g
  obtain ⟨_,_,_,_,_,_,k,b,f⟩ := g
  refine ⟨fun q a x r => ((Order.each _ q v a).2.2.2.2.2.2 x r).1,?_,k,b⟩
  intro x a t
  exact (f x a).resolve_left (by rw [(direct_iff ..).mpr t];decide)
end Dogma.Windup.Common
