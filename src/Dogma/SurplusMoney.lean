import Dogma.ExactSurplusLaw
import Dogma.CommonReading




set_option autoImplicit false
namespace Dogma.Redress.Release.Later.Extra.Quantity.Separate
open CommonReading

inductive Measure where
  | exact | lowerBound | disputed | unproved
  deriving Repr, DecidableEq

def minimum (ss : Signatures) (f : Accepted.File) :=
  f.order.claim.debtor != f.order.claim.creditor &&
    decide ((f.order.claim.debtor,Terms.mk f.order false) ∈ ss) &&
    decide ((f.order.claim.creditor,Terms.mk f.order false) ∈ ss)

def measure (ss : Signatures) (f : Accepted.File) : Measure :=
  if confirmed ss f then (if minimum ss f then .disputed else .exact)
  else (if minimum ss f then .lowerBound else .unproved)

theorem exact_iff (ss f) :
    measure ss f = .exact ↔ Bound ss f ∧ minimum ss f = false := by
  rw [← confirmed_iff]
  unfold measure
  cases confirmed ss f <;> cases minimum ss f <;> decide

theorem minimum_iff (ss f) :
    measure ss f = .lowerBound ↔
    ¬Bound ss f ∧ f.order.claim.debtor ≠ f.order.claim.creditor ∧
      (f.order.claim.debtor,Terms.mk f.order false) ∈ ss ∧
      (f.order.claim.creditor,Terms.mk f.order false) ∈ ss := by
  have g : measure ss f = .lowerBound ↔ ¬Bound ss f ∧ minimum ss f = true := by
    rw [← confirmed_iff]
    unfold measure
    cases confirmed ss f <;> cases minimum ss f <;> decide
  rw [g]
  simp [minimum,and_assoc]

structure Version where
  pact : Bool
  scope : Bool
  receipt : Bool
  account : Bool
  deriving Repr, DecidableEq

def required (ss : Signatures) (s : Sheet)
    (f : Accepted.File) (t : Moment) :=
  measure ss f == .exact &&
    decide (0 < f.order.claim.units ∧ f.order.claim.units < f.goods.act.what.units) &&
    Accepted.entered (portion (Accepted.Back.roll f t)) t && !f.otherGround &&
    PlaceRelease.grade f == .yes && matched s f t

def FileOk (ss : Signatures) (s : Sheet)
    (f : Accepted.File) (t : Moment) :=
  (Bound ss f ∧ minimum ss f = false) ∧ 0 < f.order.claim.units ∧
    f.order.claim.units < f.goods.act.what.units ∧
    Accepted.Frame (portion (Accepted.Back.roll f t)) t ∧ f.otherGround=false ∧
    PlaceRelease.grade f = .yes ∧ Assigned s f t

theorem required_iff (ss s f t) :
    required ss s f t = true ↔ FileOk ss s f t := by
  simp [required,FileOk,exact_iff,Accepted.entered_iff,matched_iff,and_assoc]

def views (ss : Signatures) (s : Sheet) (u : Instruction) (f : Accepted.File) (t : Moment) : List Version :=
  if required ss s f t then
    u.clause.pact.existsForParties.options.bind fun b =>
      (applies u f b).scope.options.bind fun e =>
        f.decision.what.finalReceipt.options.bind fun r =>
          u.onAccount.options.map fun a => ⟨b,e,r,a⟩
  else []

def Possible (ss s) (u : Instruction) (f t) (v : Version) :=
  FileOk ss s f t ∧ u.clause.pact.existsForParties.allows v.pact = true ∧
    (applies u f v.pact).scope.allows v.scope = true ∧
    f.decision.what.finalReceipt.allows v.receipt = true ∧ u.onAccount.allows v.account = true

theorem views_iff (ss s u f t v) : v ∈ views ss s u f t ↔ Possible ss s u f t v := by
  unfold views
  rw [Possible,← required_iff]
  split
  · next h =>
    simp only [Joint.collect,List.mem_map,Evidence.option_iff,h,true_and]
    constructor
    · rintro ⟨b,h,e,w,r,l,a,z,rfl⟩; exact ⟨h,w,l,z⟩
    · rintro ⟨h,w,l,z⟩; exact ⟨_,h,_,w,_,l,_,z,rfl⟩
  next h => simp [h]

def amount (s : Sheet) (u : Instruction) (f : Accepted.File) (t : Moment) (v : Version) :=
  let p := applies u f v.pact
  some (both s f t,choice p f v.scope == Chattel.Election.value && settled s f (p.payUntil.time f t))

def effect (ss s u f t) := ask (views ss s u f t) (amount s u f t)

def States (s u f t) (v : Version) (z : Bool × Bool) :=
  let p := applies u f v.pact
  (z.1 = true ↔ BothPaid s f t) ∧
    (z.2 = true ↔ Authorized p f v.scope ∧ Full s f (p.payUntil.time f t))

theorem amount_iff (s u f t v z) : amount s u f t v = some z ↔ States s u f t v z := by
  cases z
  simp only [amount,Option.some.injEq,Prod.mk.injEq,States]
  rw [and_congr (Bool.eq_iff_iff) (Bool.eq_iff_iff)]
  simp only [both_iff,Bool.and_eq_true,beq_iff_eq,choice_iff,settled_iff]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem effect_iff (ss s u f t z) :
    effect ss s u f t = .one z ↔
      (∃ v, Possible ss s u f t v) ∧ ∀ v, Possible ss s u f t v → States s u f t v z := by
  simp only [effect,one,views_iff,amount_iff]

def recorded (w : Accepted.View) (s u f t) (v : Version) :=
  make w s (applies u f v.pact) f t v.receipt v.scope

theorem independent (w s u f t) (v : Version) (r : Bool) :
    let a := make w s (applies u f v.pact) f t r v.scope
    amount s u f t v = some (a.current.tender.act.paidBoth,a.current.tender.paymentReleases) := rfl

def samePart (ss s u f t) :=
  (views ss s u f t).filter fun v => v.receipt == v.account

theorem part_iff (ss s u f t v) :
    v ∈ samePart ss s u f t ↔ Possible ss s u f t v ∧ v.receipt = v.account := by
  simp only [samePart,List.mem_filter,views_iff,beq_iff_eq]

def remaining (ss w s u f t) :=
  ask (samePart ss s u f t) fun v => (recorded w s u f t v).current.units

end Dogma.Redress.Release.Later.Extra.Quantity.Separate
