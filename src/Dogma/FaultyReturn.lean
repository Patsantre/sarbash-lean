import Dogma.ReleaseAcceptance




set_option autoImplicit false
namespace Dogma.Accepted.Back
open Redress.Release (redelivery)

structure Pact where
  sale : Deal
  issued : Key
  forKey : Key
  received : Key
  object : Object
  units : Nat
  buyer : Person
  seller : Person
  buyerAgreed : Bool
  sellerAgreed : Bool
  deriving Repr, DecidableEq
abbrev Paper := Item Pact

def roll (f : File) (t : Moment) :=
  {f with awards:=f.awards.filter fun e => e.time.through t}

def fits (f : File) (a : Paper) :=
  let b := f.order.claim
  let w := a.what
  a.deal != b.deal && w.sale==b.deal && w.issued != b.key && w.forKey==b.key &&
  w.received==f.goods.act.uid && w.object==b.object && w.units==b.units &&
  w.buyer==b.creditor && w.seller==b.debtor && w.buyerAgreed && w.sellerAgreed &&
  f.decision.time.earlier a.time

def reverse (a : Paper) : Bond :=
  ⟨a.what.issued,a.deal,a.uid,.agreement,a.what.buyer,a.what.seller,
   .doAct,a.what.object,a.what.units⟩

def permits (f : File) (t : Moment) (a : Paper) :=
  let b := f.order.claim
  let w := a.what
  a.time.through t=true ∧ a.deal≠b.deal ∧ w.sale=b.deal ∧ w.issued≠b.key ∧ w.forKey=b.key ∧
    w.received=f.goods.act.uid ∧ w.object=b.object ∧ w.units=b.units ∧
    w.buyer=b.creditor ∧ w.seller=b.debtor ∧ w.buyerAgreed=true ∧ w.sellerAgreed=true ∧
    f.decision.time.earlier a.time=true

def back (f : File) (t : Moment) (a : Option Paper) :=
  (a.filter fun e => e.time.through t && fits f e).map reverse

theorem basis (f t a y) : back f t a=some y ↔
    ∃ e,a=some e ∧ permits f t e ∧ reverse e=y := by
  cases a with
  | none => simp [back,Option.filter]
  | some e =>
    have w : (e.time.through t && fits f e)=true ↔ permits f t e := by
      simp [fits,permits,and_assoc]
    cases h : (e.time.through t && fits f e) <;> simp [back,Option.filter,← w,h]

def fresh (f : File) (t : Moment) (p : Option Paper) :=
  p.all fun a => !a.time.through t ||
    (a.uid != f.decision.uid && a.uid != f.goods.act.uid &&
      a.time != f.decision.time && a.time != f.goods.act.time &&
      (roll f t).awards.all fun e => e.uid != a.uid && e.time != a.time)

def checked (f : File) (t : Moment) (p : Option Paper) :=
  let x := roll f t
  entered x t && fresh f t p && x.faulty && !x.otherGround && x.decision.what.finalReceipt==.yes &&
  x.order.claim.debtor != x.order.claim.creditor && x.order.claim.basis==.agreement &&
  (match x.order.claim.object with | .thing _ => true | _ => false) &&
  agrees (parts x t .penalty) && agrees (parts x t .damages)

def covered (f : File) (t : Moment) :=
  met (roll f t) t .penalty && met (roll f t) t .damages

def verdict (f : File) (t : Moment) (p : Option Paper) :=
  if checked f t p then
    let x := roll f t
    some (classify .acceptance x true,
       if covered f t then State.remains else .noConclusion,back f t p)
  else none

theorem settled (f t p) (h : checked f t p=true) :
    classify .acceptance (roll f t) true=.ended := by
  have u : (roll f t).otherGround=false := by
    simp only [checked,Bool.and_eq_true,Bool.not_eq_true',and_assoc] at h
    exact h.2.2.2.1
  exact (end_iff ..).mpr ⟨u,rfl,Or.inr (Or.inl rfl)⟩

theorem example_iff (f t p o b) : verdict f t p=some (o,.remains,b) ↔
    checked f t p=true ∧ o=.ended ∧ Paid (roll f t) t .penalty ∧
    Paid (roll f t) t .damages ∧ back f t p=b := by
  cases h : checked f t p with
  | false => simp [verdict,h]
  | true =>
    have x := settled f t p h
    simp [verdict,h,x,covered,met_iff,and_assoc,show State.ended=o ↔ o=.ended from eq_comm]

theorem absent (f t p o b) : verdict f t p=some (o,.noConclusion,b) ↔
    checked f t p=true ∧ o=.ended ∧
      ¬(Paid (roll f t) t .penalty ∧ Paid (roll f t) t .damages) ∧ back f t p=b := by
  cases h : checked f t p with
  | false => simp [verdict,h]
  | true =>
    have x := settled f t p h
    simp [verdict,h,x,covered,met_iff,and_assoc,show State.ended=o ↔ o=.ended from eq_comm]

theorem alone (f t a b c) (p : verdict f t none=some (a,b,c)) :
    a=.ended ∧ c=none ∧ redelivery .compensationOnly f=false := by
  cases h : checked f t none with
  | false => simp [verdict,h] at p
  | true =>
    simp [verdict,h,settled f t none h,back] at p
    exact ⟨p.1.symm,p.2.2.symm,(Redress.Release.noTitle f).1⟩

theorem returned {f t a m n y} (p : verdict f t a=some (m,n,some y)) :
    y.debtor=f.order.claim.creditor ∧ y.creditor=f.order.claim.debtor ∧
    y.object=f.order.claim.object ∧ y.units=f.order.claim.units ∧
    y.deal≠f.order.claim.deal ∧ y.key≠f.order.claim.key ∧
    ∃ e,a=some e ∧ e.what.buyerAgreed=true ∧ e.what.sellerAgreed=true ∧
      e.what.received=f.goods.act.uid ∧ f.decision.time.earlier e.time=true ∧ e.time.through t=true := by
  simp only [verdict] at p
  split at p
  · simp only [Option.some.injEq,Prod.mk.injEq] at p
    obtain ⟨e,q,⟨u,v,_,k,_,g,d,z,h,l,r,s,w⟩,rfl⟩ := (basis ..).mp p.2.2
    exact ⟨h,l,d,z,v,k,e,q,r,s,g,w,u⟩
  · contradiction

end Dogma.Accepted.Back
