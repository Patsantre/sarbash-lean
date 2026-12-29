import Dogma.TransferExpenses



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Supplement
open Collateral

inductive Measure where | applied | literalCash
  deriving Repr, DecidableEq
inductive Finding where
  | unclearClause | removed | factsOpen | known (n : Nat)
  deriving Repr, DecidableEq
structure FromPayment where
  basis : Key
  receipt : Key
  debtor : Person
  creditor : Person
  since : Moment
  deriving Repr, DecidableEq
structure Account where
  previous : Result
  newSource : FromPayment
  baseForInterest : Finding
  otherLoss : Finding
  deriving Repr, DecidableEq
inductive Reply where
  | unsettledTitle | removedTitle | defective | calculated (a : Account)
  deriving Repr, DecidableEq

def read (condition : Option Bool) (n : Option Nat) :=
  match condition with
  | none => Finding.unclearClause
  | some false => .removed
  | some true => match n with
    | none => .factsOpen
    | some x => .known x

theorem read_iff (flag size n) :
    read flag size=.known n ↔ flag=some true ∧ size=some n := by
  cases flag with
  | none => simp [read]
  | some v => cases v <;> cases size <;> simp [read]

def interest (b : Case) (m : Measure) :=
  match m with
  | .applied => b.paid.total
  | .literalCash => b.payment.paid.delivery.what.units

def point (b : Case) (z : Result) : FromPayment :=
  ⟨b.payment.i.id,b.payment.paid.delivery.uid,z.successor.debtor,z.successor.creditor,z.date⟩

def analysis (b : Case) (m : Measure) (c : Cause) (ps : List Cost) (z : Result) : Account :=
  ⟨z,point b z,read (clause b .interest) (some (interest b m)),
    read (clause b .loss) (assess b c ps)⟩

def reply (b : Case) (m : Measure) (c : Cause) (ps : List Cost) :=
  match clause b .title with
  | none => Reply.unsettledTitle
  | some false => .removedTitle
  | some true => match titleOf b with
    | none => .defective
    | some z => .calculated (analysis b m c ps z)

theorem answer (b m c ps a) : reply b m c ps=.calculated a ↔
    ∃ z, titleOf b=some z ∧ analysis b m c ps z=a := by
  cases h : titleOf b with
  | none => cases q : clause b .title with
    | none => simp [reply,q,h]
    | some j => cases j <;> simp [reply,q,h]
  | some z =>
    have q : clause b .title=some true := ((Papers.convey_iff ..).mp h).2.1
    simp [reply,q,h]

theorem decided (b m c ps z f n l) :
    reply b m c ps=.calculated ⟨z,f,.known n,.known l⟩ ↔
      titleOf b=some z ∧ point b z=f ∧ clause b .interest=some true ∧ interest b m=n ∧
      clause b .loss=some true ∧ EventKeys.Unique (ps.map Cost.uid) ∧ Counted b c ps l := by
  rw [answer]
  simp only [analysis,Account.mk.injEq,read_iff,assessment,Option.some.injEq,and_assoc]
  constructor
  · rintro ⟨_,p,rfl,t⟩;exact ⟨p,t⟩
  rintro ⟨p,t⟩;exact ⟨_,p,rfl,t⟩

theorem components (b m c ps a) (ok : reply b m c ps=.calculated a) :
    Papers.bound b.payment b.claim b.paid=true ∧
    a.newSource=⟨b.payment.i.id,b.payment.paid.delivery.uid,b.payment.i.debtor,
      b.payment.i.surety,b.payment.move.date⟩ ∧
    a.previous.successor.units=interest b .applied ∧
    a.previous.held+a.previous.successor.units=b.payment.primary.b.units ∧
    interest b .applied≤interest b .literalCash ∧
    interest b .applied=b.paid.price+b.paid.previous+b.paid.penalty+b.paid.loss+b.paid.costs := by
  obtain ⟨z,h,rfl⟩ := (answer ..).mp ok
  obtain ⟨bd,_,law,eq⟩ := (Papers.convey_iff ..).mp h
  have r := (title ..).mpr ⟨law,eq⟩
  obtain ⟨_,_,d,p,_,k,u,s,_⟩ := extent _ _ _ r
  have size := ((Papers.bound_iff ..).mp bd).2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,paid,_⟩ := law
  refine ⟨bd,?_,u.trans size.symm,s,?_,rfl⟩
  · simp [analysis,point,d,p,k]
  change b.paid.total ≤ b.payment.paid.delivery.what.units
  rw [size];exact paid.2.2.2.2.2.2.2.2

theorem alongside (b m c ps a g v n r)
    (ok : reply b m c ps=.calculated a) :
    r ∈ quotes b g v n ↔ clause b .security=some true ∧ other b g=true ∧
      Covered a.previous g r.interest ∧ Feasible v a.previous n r := by
  obtain ⟨z,h,rfl⟩ := (answer ..).mp ok
  simp [quoted,h,analysis]
end Dogma.Personal.Transfer.Supplement
