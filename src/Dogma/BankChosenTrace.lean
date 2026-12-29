import Dogma.BankChosen
import Dogma.BankRecognition
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Venue.Bank.Selection.ServiceRisk
open Path

def prepared (k : Bool) (f : File) (t : Moment) :=
  let b := f.order.what.destination
  let a := f.c.claim
  f.closedThrough.any t.through && f.order.deal==a.deal && f.order.what.debt==a &&
    f.c.born.through f.order.time && f.order.time.through t &&
    0<f.order.what.amount && f.order.what.amount≤a.units &&
    chose k f.c b && distinct f.c b &&
    Trace.ordered (atDate f t) && (atDate f t).all (linked f.order)

def Ready (k : Bool) (f : File) (t : Moment) :=
    (∃ d,f.closedThrough=some d ∧ t.through d=true) ∧
    f.order.deal=f.c.claim.deal ∧ f.order.what.debt=f.c.claim ∧
    f.c.born.through f.order.time=true ∧ f.order.time.through t=true ∧
    0<f.order.what.amount ∧ f.order.what.amount≤f.c.claim.units ∧
    ByCreditor k f.c f.order.what.destination ∧ Distinct f.c f.order.what.destination ∧
    Trace.Admissible (atDate f t) ∧ ∀ r∈atDate f t, Records f.order r

theorem ready (k f t) : prepared k f t=true ↔ Ready k f t := by
  cases h : f.closedThrough <;>
    simp [prepared,Ready,h,Option.any,Trace.ordered_iff,List.all_eq_true,distinct_iff,
      records,chosen,and_assoc]

def audit (k : Bool) (f : File) (t : Moment) :=
  if prepared k f t then Path.read f.order.what.destination (atDate f t) else none

theorem chainOf (k f t z) : audit k f t=some z ↔
    Ready k f t ∧ Chain f.order.what.destination (atDate f t) z := by
  rw [audit,Defects.if_result,ready,chain]

theorem addressed (k f t z) (h : audit k f t=some z) :
    risk k f.c f.order.what.destination=some f.c.claim.creditor ∧
    (inspect f t=some z ↔ Match f.c f.order.what.destination) := by
  obtain ⟨⟨a,b,c,d,e,i,j,q,_,m,n⟩,s⟩ := (chainOf ..).mp h
  refine ⟨(allocation ..).mpr ⟨q,rfl⟩,?_⟩
  rw [ledger,valid]
  obtain ⟨_,_,_,_,_,y,v⟩ := q
  constructor
  · rintro ⟨⟨_,_,_,_,_,_,_,p,_⟩,_⟩; exact p
  exact fun p => ⟨⟨a,b,c,d,e,i,j,p,y,v,m,n⟩,s⟩

theorem book (k f t z) (h : audit k f t=some z) (r) :
    first z=some r ↔ r∈atDate f t ∧ InBook f.c f.order.what.destination r.what.entry := by
  obtain ⟨⟨_,_,e,_,_,pos,_,⟨_,a,_,_,u,_,_⟩,m,_,all⟩,w⟩ := (chainOf ..).mp h
  rw [atInstitution _ _ _ w m.1 r]
  apply and_congr_right
  intro n
  obtain ⟨_,_,_,_,_,d,p,b,s,_⟩ := all r n
  rw [e] at d p b
  constructor
  · intro j
    simp only [isBank,here,Bool.and_eq_true,beq_iff_eq] at j
    exact ⟨a,m.1,d,p,b,u,j.1,j.2,s.symm ▸ pos⟩
  · rintro ⟨_,_,_,_,_,_,x,y,_⟩
    simp [isBank,here,x,y]

theorem amount (k f t z) (h : audit k f t=some z) :
    credit .clientEntry z≤credit .bankEntry z ∧
    credit .bankEntry z≤f.order.what.amount ∧ f.order.what.amount≤f.c.claim.units := by
  obtain ⟨⟨_,_,_,_,_,_,lim,_,m,_,all⟩,s⟩ := (chainOf ..).mp h
  have b (x) (p : first z=some x) : x.what.entry.amount=f.order.what.amount := by
    obtain ⟨_,_,_,_,_,_,_,_,q,_⟩ := all x ((book _ _ _ _ h x).mp p).1
    exact q
  have c (x) (p : last z=some x) : x.what.entry.amount=f.order.what.amount := by
    obtain ⟨_,_,_,_,_,_,_,_,q,_⟩ := all x ((atClient _ _ _ s m.1 x).mp p).1
    exact q
  cases z with
  | transit => exact ⟨Nat.le_refl 0,Nat.zero_le _,lim⟩
  | institution x =>
    have a := b x rfl
    simp [credit,first,last,a,lim]
  | customer x y =>
    have a := b x rfl
    have e := c y rfl
    simp [credit,first,last,a,e,lim]
end Dogma.Venue.Bank.Selection.ServiceRisk
