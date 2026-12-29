import Dogma.MixedOpportunity
import Dogma.Venue



set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Weather
structure Seen where
  load : Key
  warehouse : Key
  buyer : Person
  learned : Moment
  deriving DecidableEq, Repr
structure Storage where
  warehouse : Key
  buyer : Person
  freeFrom : Moment
  freeUntil : Moment
  capacity : Nat
  start : Moment
  finish : Moment
  possible : Bool
  protects : Nat
  deriving DecidableEq, Repr
structure Case where
  file : Fault.File
  venue : Venue.Case
  item : Key
  intended : Key
  actual : Key
  owns : List (Person × Key)
  shipment : Item Delivery
  badWeather : Moment
  spoiled : Nat
  price : Nat
  currency : Key
  lossId : Key
  linked : Bool
  notice : Option Seen
  plan : Storage
  reasonable : Bool
  ignored : Evidence
  evaluated : Moment
  hearing : Moment

def loss (x : Case) : Loss :=
  let b := x.file.breach.debt
  ⟨x.lossId,b.deal,b.key,b.creditor,b.debtor,x.badWeather,x.linked,x.currency,x.price*x.spoiled⟩



def route (x : Case) :=
  let b := x.file.breach.debt
  x.venue.claim==b && x.venue.born.through x.shipment.time &&
  x.venue.category==Venue.Category.goods (.deliver x.intended) &&
  x.venue.pointers.written.contract==some x.intended &&
  decide (x.intended∈Venue.answers .quote .all false x.venue) &&
  x.actual != x.intended && decide ((b.creditor,x.actual)∈x.owns ∧ (b.creditor,x.intended)∈x.owns) &&
  b.basis==Ground.agreement && b.object==Object.thing x.item &&
  b.direct x.shipment && x.shipment.what.units==b.units &&
  x.file.breach.event==x.shipment.time && x.file.breach.kind==Breach.defective

def Wrong (x : Case) :=
  let b := x.file.breach.debt
  x.venue.claim=b ∧ x.venue.born.through x.shipment.time=true ∧
  x.venue.category=.goods (.deliver x.intended) ∧
  x.venue.pointers.written.contract=some x.intended ∧
  Venue.Legal .quote .all false x.venue x.intended ∧ x.actual≠x.intended ∧
  (b.creditor,x.actual)∈x.owns ∧ (b.creditor,x.intended)∈x.owns ∧ b.basis=.agreement ∧ b.object=.thing x.item ∧
  Qualifies b x.shipment ∧ x.shipment.what.units=b.units ∧
  x.file.breach.event=x.shipment.time ∧ x.file.breach.kind=.defective

theorem place (x) : route x=true ↔ Wrong x := by
  simp [route,Wrong,Venue.answers_iff,direct_iff,and_assoc]
theorem differs (x) (h : Wrong x) :
    x.actual ∉ Venue.answers .quote .all false x.venue := by
  obtain ⟨_,_,_,s,_,q,_⟩ := h
  intro k
  have c : Venue.Contains .quote x.venue x.intended :=
    .inl (by simp [Standard.Places.addresses,s,List.bind,Option.toList])
  exact q (((Venue.answers_iff ..).mp k).2 rfl _ c).symm

def damage (x : Case) :=
  x.shipment.time.earlier x.badWeather &&
  decide (0<x.spoiled ∧ x.spoiled<x.shipment.what.units ∧ 0<x.price) &&
  x.linked && Fault.degree x.file (Fault.record x.file.close x.hearing)==some Fault.Degree.simple &&
  Fault.resolve .business .text x.file x.hearing==Fault.Result.culpable

def chance (x : Case) (w : Seen) :=
  let s := x.plan
  let buyer := x.file.breach.debt.creditor
  w.load==x.shipment.uid && w.warehouse==x.actual && w.buyer==buyer &&
  x.shipment.time.through w.learned && w.learned.through s.start &&
  s.warehouse==x.actual && s.buyer==buyer && s.freeFrom.through s.start &&
  s.start.earlier s.finish && s.finish.through s.freeUntil && s.finish.earlier x.badWeather &&
  s.possible && decide (0<s.protects ∧ s.protects≤s.capacity ∧ s.protects≤x.spoiled)

def Available (x : Case) (w : Seen) :=
  let s := x.plan
  let buyer := x.file.breach.debt.creditor
  w.load=x.shipment.uid ∧ w.warehouse=x.actual ∧ w.buyer=buyer ∧
  x.shipment.time.through w.learned=true ∧ w.learned.through s.start=true ∧
  s.warehouse=x.actual ∧ s.buyer=buyer ∧ s.freeFrom.through s.start=true ∧
  s.start.earlier s.finish=true ∧ s.finish.through s.freeUntil=true ∧ s.finish.earlier x.badWeather=true ∧
  s.possible=true ∧ 0<s.protects ∧ s.protects≤s.capacity ∧ s.protects≤x.spoiled

theorem ready (x w) : chance x w=true ↔ Available x w := by
  simp [chance,Available,and_assoc]

def room (x : Case) := x.notice.any (chance x)
def matter (x : Case) : Opportunity.Matter :=
  ⟨x.file,loss x,x.evaluated,x.hearing,x.reasonable,true,
    if room x then x.price*x.plan.protects else 0,false,x.ignored⟩

theorem usable (x) : room x=true ↔ ∃ w,x.notice=some w ∧ Available x w := by
  cases e : x.notice <;> simp [room,e,Option.any,ready]

theorem cap (x) : (matter x).preventable≤(loss x).units := by
  cases h : room x
  · simp [matter,h]
  obtain ⟨w,_,a⟩ := (usable ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := a
  simp only [matter,h,if_true,loss]
  exact Nat.mul_le_mul_left _ q

end Dogma.Redress.Shared.Division.Weather
