import Dogma.MovedVisit


set_option autoImplicit false
namespace Dogma.Venue.Increase

structure Danger where
  key : Key
  change : Item Move
  deriving Repr, DecidableEq

structure Account where
  change : Item Move
  incurredBy : Person
  currency : Key
  usualCost : Nat
  actualCost : Nat
  increaseFrom : Option (Item Move)
  extraDanger : Option Danger
  deriving Repr, DecidableEq

abbrev Statement := Item Account

def qualify (k : Statement) :=
  let a := k.what
  let x := a.change
  let r := a.extraDanger
  Extra.mk a.incurredBy a.usualCost a.actualCost (a.increaseFrom==some x)
    (r.map Danger.key) (r.any (fun z => z.change==x))

def filed (k : Statement) (t : Moment) :=
  let x := k.what.change
  x.uid != k.uid && x.deal==x.what.before.claim.deal && x.time==x.what.date &&
    k.deal==x.deal && x.time.earlier k.time && k.time.through t &&
    changed .quote x.what t && pair x.what.before.claim x.what.movedBy k.what.incurredBy

def Docket (k : Statement) (t : Moment) :=
  let x := k.what.change
  x.uid≠k.uid ∧ x.deal=x.what.before.claim.deal ∧ x.time=x.what.date ∧
    k.deal=x.deal ∧ x.time.earlier k.time=true ∧ k.time.through t=true ∧
    Moved .quote x.what t ∧ Parties x.what.before.claim x.what.movedBy k.what.incurredBy

theorem filed_iff (k t) : filed k t=true ↔ Docket k t := by
  simp [filed,Docket,changed_iff,pair_iff,and_assoc]

def bill (k : Statement) (t : Moment) :=
  if filed k t then cost .quote k.what.change.what t (qualify k) else none

def peril (k : Statement) (t : Moment) :=
  if filed k t then risk .quote k.what.change.what t (qualify k) else none

theorem bill_iff (k t a b n) : bill k t=some (a,b,n) ↔
    Docket k t ∧ k.what.increaseFrom=some k.what.change ∧
    0<n ∧ k.what.usualCost+n=k.what.actualCost ∧
    k.what.change.what.movedBy=a ∧ k.what.incurredBy=b := by
  cases h : filed k t
  · simp [bill,h,← filed_iff]
  · have v := (filed_iff ..).mp h
    obtain ⟨_,_,_,_,_,_,m,p⟩ := (filed_iff ..).mp h
    simp [bill,h,cost_iff,qualify,m,p,v]

theorem peril_iff (k t a r) : peril k t=some (a,r) ↔
    Docket k t ∧ k.what.extraDanger=some ⟨r,k.what.change⟩ ∧
    k.what.change.what.movedBy=a := by
  cases h : filed k t
  · simp [peril,h,← filed_iff]
  · have v := (filed_iff ..).mp h
    obtain ⟨_,_,_,_,_,_,m,p⟩ := (filed_iff ..).mp h
    cases e : k.what.extraDanger with
    | none => simp [peril,h,risk_iff,qualify,e,Option.any]
    | some d =>
      cases d
      simp [peril,h,risk_iff,qualify,m,p,v,e,Option.any,and_comm,and_assoc,and_left_comm]

theorem oneChange (k t a b n c r)
    (u : bill k t=some (a,b,n)) (v : peril k t=some (c,r)) :
    a=c ∧ b≠a ∧ k.what.increaseFrom=some k.what.change ∧
      k.what.extraDanger=some ⟨r,k.what.change⟩ := by
  obtain ⟨⟨_,_,_,_,_,_,_,ne,_⟩,d,_,_,x,y⟩ := (bill_iff ..).mp u
  obtain ⟨_,g,w⟩ := (peril_iff ..).mp v
  exact ⟨x.symm.trans w,by rw [← x,← y]; exact Ne.symm ne,d,g⟩

theorem journey (k t x out danger) (u : filed k t=true)
    (v : Journey.assessed k.what.change.what t (qualify k) x=some (out,danger)) :
    bill k t=out ∧ peril k t=danger := by
  have g := ((Journey.assessed_iff ..).mp v).2.2
  simpa [bill,peril,u] using g

end Dogma.Venue.Increase
