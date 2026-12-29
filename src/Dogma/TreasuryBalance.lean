import Dogma.Treasury
import Dogma.EventKeys
set_option autoImplicit false
namespace Dogma.Edict.Treasury

def payments (a : Claim) (t : Moment) (xs : List (Item Delivery)) :=
  Trace.snapshot xs a.caseFile.debt.deal t

def separate (a : Claim) (t : Moment) (xs : List (Item Delivery)) :=
  EventKeys.disjoint (positions a t) (payments a t xs)

def due (v : Reading) (a : Claim) (t : Moment) (u y : Bool) (xs : List (Item Delivery)) :=
  if separate a t xs then Redress.demand (event a) t a.cost (gates a t u y && relief v a t) (payments a t xs) else none

theorem sameRegister (v a t u y xs ys) (eq : payments a t xs=payments a t ys) :
    due v a t u y xs=due v a t u y ys := by
  simp only [due,separate,eq]

theorem balance (v a t u y xs n) :
    due v a t u y xs=some n ↔
    ∃ b, claim v a t u y=some b ∧ Trace.Admissible (payments a t xs) ∧ separate a t xs=true ∧
    ∃ k, Received b t ((payments a t xs).filter fun e => a.cost.atTime.through e.time) k ∧ b.units-k=n :=
  by
    have h : Redress.demand (event a) t a.cost (gates a t u y && relief v a t) (payments a t xs)=some n ↔
        ∃ b, claim v a t u y=some b ∧ Trace.Admissible (payments a t xs) ∧
        ∃ k, Received b t ((payments a t xs).filter fun e => a.cost.atTime.through e.time) k ∧ b.units-k=n :=
      Redress.demand_iff ..
    cases g : separate a t xs <;> simp [due,g,h]

theorem distinctActions (v a t u y xs n) (h : due v a t u y xs=some n) :
    ∀ p ∈ positions a t, ∀ r ∈ payments a t xs, p.uid≠r.uid := by
  obtain ⟨_,_,_,g,_⟩ := (balance ..).mp h
  exact (EventKeys.disjoint_iff ..).mp g

theorem sameReading (v a t u y xs n) (h : due v a t u y xs=some n)
    (p : Item Shipment) (mem : p ∈ positions a t) (i : Nat)
    (low : p.what.part.lo≤i) (high : i<p.what.part.hi)
    (gl : (orderOf a).scope.lo≤i) (gh : i<(orderOf a).scope.hi) :
    (Revival.result a.revival a.interval a.caseFile p.time t).canShip=true := by
  obtain ⟨_,b,_⟩ := (balance ..).mp h
  have k := ((ground ..).mp b).1
  exact permittedShipment _ _ k.2.2.2.2.1 _ mem i low high gl gh

inductive Decision where
  | incompatibleDelivery (state : Status)
  | reviewed (state : Status) (balance : Option Nat)
  deriving Repr, DecidableEq

def consider (v : Reading) (a : Claim) (t : Moment) (u y : Bool) (xs : List (Item Delivery)) :=
  let now := decided a t t
  if !history a t then Decision.incompatibleDelivery now
  else .reviewed now (due v a t u y xs)

theorem independent (v a t u y xs ys) (eq : payments a t xs=payments a t ys) :
    consider v a t u y xs=consider v a t u y ys := by
  simp only [consider,sameRegister v a t u y xs ys eq]

theorem reported (v a t u y xs state n) :
    consider v a t u y xs=.reviewed state n ↔
      history a t=true ∧ state=Revival.result a.revival a.interval a.caseFile t t ∧
      n=due v a t u y xs := by
  cases e : history a t <;> simp [consider,e,decided]
  exact and_congr eq_comm eq_comm

theorem bounded (v a t u y xs n) (h : due v a t u y xs=some n) :
    n≤a.cost.units ∧ ∃ paid, Received (Redress.newDuty (event a) a.cost) t
    ((payments a t xs).filter fun e => a.cost.atTime.through e.time) paid ∧
    n+min paid a.cost.units=a.cost.units := by
  obtain ⟨b,g,_,_,k,r,e⟩ := (balance ..).mp h
  obtain ⟨_,_,_,_,_,rfl⟩ := (ground ..).mp g
  change a.cost.units-k=n at e
  exact ⟨by omega,k,r,by omega⟩

def status (v : Reading) (a : Claim) (t : Moment) (u : Evidence) (y : Bool) :=
  Evidence.conclude u.options fun g => (claim v a t g y).isSome

theorem possibility (v a t u y) :
    (status v a t u y).allows true=true ↔ u.allows true=true ∧ ∃ b, claim v a t true y=some b := by
  simp only [status,Evidence.conclude_iff,Evidence.option_iff]
  constructor
  · rintro ⟨z,h,m⟩
    cases e : claim v a t z y with
    | none => simp [e] at m
    | some b =>
      have k : z=true := ((ground ..).mp e).1.2.1
      rw [k] at h e
      exact ⟨h,b,e⟩
  · rintro ⟨h,b,e⟩
    exact ⟨true,h,by rw [e];rfl⟩

theorem expense (v a t u y b) (p : claim v a t u y=some b) :
    a.cost.deal=(orderOf a).target.deal ∧ a.cost.obligation=(orderOf a).id ∧
    a.cost.victim=a.claimant ∧ a.cost.responsibleFor=(orderOf a).fromWho.treasury ∧
    (orderOf a).starts.through a.cost.atTime=true ∧ a.cost.atTime.earlier (endOf a).since=true ∧
    a.cost.linked=true ∧ a.head≠.priceReceived := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,n,k,_,_⟩,_,_,⟨_,w,g,e,c,d,h,_⟩,_⟩ := (ground ..).mp p
  exact ⟨g,e,c,d,(Bool.and_eq_true .. |>.mp w).1,n,h,k⟩
end Dogma.Edict.Treasury
