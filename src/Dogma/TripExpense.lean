import Dogma.MoveRepaid


set_option autoImplicit false
namespace Dogma.Venue.Increase.Travel
open Journey (Trip assessed)

structure Record where
  account : Statement
  basedOn : Trip
  deriving Repr, DecidableEq

def inclusive (d : Record) (t : Moment) (x : Trip) (ys : List (Item Refund)) :=
  let k := d.account
  x==d.basedOn && x.arrived.uid != k.uid && x.arrived.uid != k.what.change.uid &&
    x.arrived.time.earlier k.time && filed k t &&
    (byDate t ys).all (fun y => y.uid != x.arrived.uid) &&
    (assessed k.what.change.what t (qualify k) x).isSome

def Covers (d : Record) (t : Moment) (x : Trip) (ys : List (Item Refund)) :=
  let k := d.account
  x=d.basedOn ∧ x.arrived.uid≠k.uid ∧ x.arrived.uid≠k.what.change.uid ∧
    x.arrived.time.earlier k.time=true ∧ Docket k t ∧
    (∀ y∈byDate t ys,y.uid≠x.arrived.uid) ∧
    assessed k.what.change.what t (qualify k) x=some (bill k t,peril k t)

theorem covers_iff (d t x ys) : inclusive d t x ys=true ↔ Covers d t x ys := by
  simp only [inclusive,Covers,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    List.all_eq_true,and_assoc,←filed_iff]
  constructor
  · rintro ⟨a,b,c,g,h,j,y⟩
    cases e : assessed d.account.what.change.what t (qualify d.account) x with
    | none => simp [e] at y
    | some z =>
      obtain ⟨cost,risk⟩ := journey _ _ _ z.1 z.2 h e
      exact ⟨a,b,c,g,h,j,by rw [cost,risk]⟩
  · rintro ⟨a,b,c,g,h,j,y⟩
    exact ⟨a,b,c,g,h,j,by simp [y]⟩

def outstanding (d : Record) (t : Moment) (x : Trip) (ys : List (Item Refund)) :=
  if inclusive d t x ys then rest d.account t ys else none

theorem attributed (d t x ys n) : outstanding d t x ys=some n ↔
    Covers d t x ys ∧ rest d.account t ys=some n := by
  cases h : inclusive d t x ys <;> simp [outstanding,h,←covers_iff]

theorem tied (d t x ys n) (h : outstanding d t x ys=some n) :
    x.arrived.time.earlier d.account.time=true ∧
    d.account.what.usualCost+received (byDate t ys)+n=d.account.what.actualCost ∧
    d.account.what.change.what.movedBy=x.arrived.what.whom ∧
    d.account.what.incurredBy=x.arrived.what.who ∧
    (∀ y∈byDate t ys, y.uid≠x.arrived.uid ∧ y.what.account=d.account ∧
      x.arrived.time.earlier y.time=true ∧ y.what.recipient=x.arrived.what.who) := by
  obtain ⟨⟨_,_,_,p,_,ids,a⟩,b⟩ := (attributed ..).mp h
  obtain ⟨j,_,all,_⟩ := (rest_iff ..).mp b
  rw [j] at a
  obtain ⟨g,u,_⟩ := Journey.roles _ _ _ _ _ _ _ _ a
  refine ⟨p,(total _ _ _ _ b).1,g,u,?_⟩
  intro y m
  obtain ⟨_,_,_,later,k,_,recip,_⟩ := all y m
  exact ⟨ids y m,k,Moment.trans p later,recip.trans u⟩

theorem uniqueTrip (d t x ys n x' t' ys' n')
    (a : outstanding d t x ys=some n) (b : outstanding d t' x' ys'=some n') : x=x' :=
  ((attributed ..).mp a).1.1.trans ((attributed ..).mp b).1.1.symm
end Dogma.Venue.Increase.Travel
