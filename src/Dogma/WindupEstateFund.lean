import Dogma.WindupEstateLedger


set_option autoImplicit false
namespace Dogma.Windup.Pool
open Order (Estate given requested)
open Common (free)

def apart (p : Fund.Plan) (deal : Deal) (key : Key) :=
  let d := p.opening.obligation
  deal != d.deal || (key != d.key && key != p.keyReserve)

theorem apart_iff (p a k) : apart p a k=true ↔
    (a,k)≠(p.opening.obligation.deal,p.opening.obligation.key) ∧
    (a,k)≠(p.opening.obligation.deal,p.keyReserve) := by
  by_cases h : a=p.opening.obligation.deal <;> simp [apart,h]

def separate (e : Estate) (p : Fund.Plan) (xs : List (Item Delivery)) :=
  e.entry==p.opening.entry && e.unit==p.currency &&
  apart p e.property.transfer.deal e.property.transfer.what.forKey &&
  (e.claims.all fun q => apart p q.obligation.deal q.obligation.key) &&
  Many.distinct ((Order.events e ++ xs).map Item.uid) &&
  Many.distinct ((Order.events e ++ xs).map Item.time) &&
  xs.all fun x => !(Fund.capital p).direct x || x.time.earlier e.property.transfer.time

theorem sameKeys (e : Estate) (p : Fund.Plan) (xs)
    (a : p.opening.obligation.deal=e.property.transfer.deal)
    (b : ∀ q ∈ e.claims,e.property.transfer.deal=q.obligation.deal) :
    Common.separate e p xs=true ↔ separate e p xs=true := by
  have z : (∀ q ∈ e.claims,apart p q.obligation.deal q.obligation.key=true) ↔
      ∀ q ∈ e.claims,q.obligation.key≠p.opening.obligation.key ∧
        q.obligation.key≠p.keyReserve := by
    constructor
    · intro k q m
      have j := k q m
      simpa [apart,←b q m,a] using j
    · intro k q m
      simpa [apart,←b q m,a] using k q m
  simp only [Common.separate,separate,Bool.and_eq_true,List.all_eq_true,z,beq_iff_eq,bne_iff_ne]
  simp [apart,a,ne_comm,and_assoc]

def assess (e : Estate) (p : Fund.Plan) (xs : List (Item Delivery)) (c s : Moment) (extra : Nat) :=
  (Fund.funded p c s xs extra).bind fun z =>
    let r := z.ledger.reserved
    if separate e p xs && r==Fund.target p && decide (r≤e.property.cash) &&
      Pool.ready (free e r) then some z else none

theorem assessed (e p xs c s extra z) :
    assess e p xs c s extra=some z ↔ Fund.run p c s xs=some z.ledger ∧
    Fund.Accounts z extra ∧ separate e p xs=true ∧ z.ledger.reserved=Fund.target p ∧
    z.ledger.reserved≤e.property.cash ∧ Pool.ready (free e z.ledger.reserved)=true := by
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
  obtain ⟨r,a,k,_,m,b⟩ := (assessed ..).mp h
  obtain ⟨_,_,_,_,w,_⟩ := Pool.account _ b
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
  obtain ⟨_,_,g,_,_,v⟩ := (assessed ..).mp h
  simp only [separate,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Many.distinct_iff,and_assoc] at g
  obtain ⟨_,_,_,_,k,b,f⟩ := g
  refine ⟨fun q a x r => ((Pool.each _ q v a).2.2.2.2.2.2 x r).1,?_,k,b⟩
  intro x a t
  exact (f x a).resolve_left (by rw [(direct_iff ..).mpr t];decide)

theorem oldReserve (e p xs c s extra z) :
    Common.assess e p xs c s extra=some z ↔
    assess e p xs c s extra=some z ∧
      p.opening.obligation.deal=e.property.transfer.deal ∧
      ∀ q ∈ e.claims,e.property.transfer.deal=q.obligation.deal := by
  rw [Common.exact,assessed,same]
  constructor
  · rintro ⟨r,a,k,b,g,j,w⟩
    have h := k
    simp only [Common.separate,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
    have t := h.2.2.1
    exact ⟨⟨r,a,(sameKeys e p xs t w).mp k,b,g,j⟩,t,w⟩
  rintro ⟨⟨r,a,k,b,g,j⟩,t,w⟩
  exact ⟨r,a,(sameKeys e p xs t w).mpr k,b,g,j,w⟩
end Dogma.Windup.Pool
