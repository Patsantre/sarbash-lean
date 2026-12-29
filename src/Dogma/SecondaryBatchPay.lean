import Dogma.SecondaryBatchNotice



set_option autoImplicit false
namespace Dogma.Secondary.Triangle.Batch
open Means.Instant

structure Figures where
  priorTotal : Nat
  original : Nat
  adjusted : Nat
  saved : Nat
  deriving Repr, DecidableEq

def make (i : Plan) (r : Result) (d : Lot) :=
  let b := i.x.file.relation.debt
  let old := b.units-r.booked.principalLeft+volume b i.t i.previous
  let u := b.units-old
  let v := d.lower-old
  Figures.mk old u v (u-v)

def stable (x : Claim) :=
  let t := x.demand.time
  x.file.entries.all (fun e => e.time.earlier t) &&
    x.file.history.answer.all (fun a => a.time.earlier t && a.what.received.all (fun u => u.earlier t))

def quote (i : Plan) (d : Lot) (w : Response) := do
  let r ← hearClaim i.x
  if ready i d w && stable i.x && r.booked.principalLeft==i.x.demand.what.amount then
    some (make i r d) else none

theorem priced (i d w z) : quote i d w=some z ↔
    Prepared i d w ∧ stable i.x=true ∧
    ∃ r,Reviewed i.x r ∧ r.booked.principalLeft=i.x.demand.what.amount ∧ z=make i r d := by
  cases g : hearClaim i.x with
  | none => simp [quote,g,←hearing]
  | some r =>
    simp [quote,g,←hearing,←preparation,bind,Option.bind,and_assoc]
    intros;exact eq_comm

theorem less {i d w z} (h : quote i d w=some z) :
    let b := i.x.file.relation.debt
    z.priorTotal=b.units-i.x.demand.what.amount+volume b i.t i.previous ∧
    z.original=b.units-z.priorTotal ∧ z.adjusted=d.lower-z.priorTotal ∧
    z.adjusted+z.saved=z.original ∧ z.saved=min z.original (b.units-d.lower) ∧
    (0<z.original → z.adjusted<z.original) ∧ z.original≤i.x.demand.what.amount ∧
    z.original≤i.x.file.relation.bound := by
  obtain ⟨a,_,r,y,t,rfl⟩ := (priced ..).mp h
  obtain ⟨_,_,_,_,_,_,_,⟨⟨_,_,_,_,_,_,_,_,m,_⟩,_⟩⟩ := a
  have k := (bound ((hearing ..).mpr y)).2.2.1
  simp only [make,t]
  exact ⟨trivial,trivial,trivial,by omega,by omega,by intro e; omega,by omega,by omega⟩



def applied (z : Figures) (price : Nat) := min z.priorTotal price
def excess (z : Figures) (price : Nat) := z.priorTotal-price

theorem early {i d w z} (h : quote i d w=some z) :
    let n := i.x.file.relation.debt.units
    applied z n+excess z n=z.priorTotal ∧ applied z n+z.original=n ∧
    applied z d.lower+excess z d.lower=z.priorTotal ∧ applied z d.lower+z.adjusted=d.lower ∧
    (0<excess z d.lower → z.adjusted=0) := by
  obtain ⟨_,c,g,_⟩ := less h
  simp only [applied,excess]
  omega

def planAt (p : Payment) (a : Notice.File) : Plan :=
  ⟨p.x,p.actual.time,p.before,a,p.complete⟩

def checkPay (p : Payment) (a : Notice.File) (d : Lot) (w : Response) := do
  let z ← quote (planAt p a) d w
  if decide (p.actual.uid∈numbers d w ++ Notice.added (notices (planAt p a))) then none else
    let f ← ledger p d.lower
    some (z,f)

theorem settled (p a d w z f) : checkPay p a d w=some (z,f) ↔
    quote (planAt p a) d w=some z ∧
    p.actual.uid∉numbers d w ++ Notice.added (notices (planAt p a)) ∧
    ledger p d.lower=some f := by
  cases h : quote (planAt p a) d w with
  | none => simp [checkPay,h]
  | some x =>
    simp only [checkPay,h,bind,Option.bind,decide_eq_true_eq,Option.some.injEq]
    split
    · next g => simp [g]
    next g =>
      cases ledger p d.lower <;> simp [g]


theorem matched {p a d w z f} (h : checkPay p a d w=some (z,f)) :
    paidToCreditor p=true ∧ f.paid=p.actual.what.units ∧ f.price=d.lower ∧
    f.used=min z.adjusted f.paid ∧ f.external=z.adjusted-f.paid ∧ f.extra=f.paid-z.adjusted ∧
    (f.extra=0 ∧ f.external=0 ↔ f.paid=z.adjusted) ∧
    (f.paid=z.original → f.extra=z.saved) := by
  obtain ⟨g,_,k⟩ := (settled ..).mp h
  have hit := (balanced k).1
  obtain ⟨b,c,u,v,_⟩ := less g
  obtain ⟨_,_,r,_,m,rfl⟩ := (closed ..).mp k
  simp only [compute,initial,previously,further,planAt,m] at b c u v ⊢
  exact ⟨hit,trivial,trivial,by omega,by omega,by omega,by omega,by omega⟩

end Dogma.Secondary.Triangle.Batch
