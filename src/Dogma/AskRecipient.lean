import Dogma.Verification
import Dogma.RecipientRelay
import Dogma.EventKeys


set_option autoImplicit false
namespace Dogma.Verification.Request
open Recipient
inductive Proof where | personal | delegate
  deriving Repr, DecidableEq
structure Ask where
  forDebt : Bond
  byWhom : Person
  toWhom : Person
  receiver : Person
  about : Proof
  deriving Repr, DecidableEq

def subject (b : Bond) (to_ : Person) :=
  if to_=b.creditor then Proof.personal else .delegate

def matchAsk (b : Bond) (e : Item Delivery) (x : Item Ask) :=
  x.deal==b.deal && x.what.forDebt==b && x.what.byWhom==b.debtor &&
  x.what.toWhom==b.creditor && x.what.receiver==e.what.recipient &&
  x.what.about==subject b e.what.recipient && x.time.through e.time

def Relevant (b : Bond) (e : Item Delivery) (x : Item Ask) :=
  x.deal=b.deal ∧ x.what.forDebt=b ∧ x.what.byWhom=b.debtor ∧
  x.what.toWhom=b.creditor ∧ x.what.receiver=e.what.recipient ∧
  x.what.about=subject b e.what.recipient ∧ x.time.through e.time=true

theorem request (b e) (xs : List (Item Ask)) :
    xs.any (matchAsk b e)=true ↔ ∃ x∈xs, Relevant b e x := by
  simp [List.any_eq_true,matchAsk,Relevant,and_assoc]

structure Result where
  entitled : Bool
  asked : Bool
  answerDue : Bool
  bearsRisk : Bool
  account : Account
  claim : Option Demand
  deriving Repr, DecidableEq

def rights (l : Limits) (b : Bond) (e : Item Delivery) (xs : List (Item Ask)) (a : Account) :=
  let asked := xs.any (matchAsk b e)
  Result.mk (demandProof l) asked (DutyToShow l asked) (exposure l asked) a (stillOwed b a)
def before {α : Type} (t : Moment) (xs : List (Item α)) :=
  xs.filter (fun x => x.time.through t)
def scope (f : File) (e : Item Delivery) (ys : List (Item Delivery))
    (xs : List (Item Ask)) (t : Moment) :=
  f.bond.debtor != f.bond.creditor && e.what.recipient != f.bond.debtor &&
    e.time.through t && Trace.ordered (before t xs) &&
    EventKeys.disjoint (before t xs) (e::before t ys)

def assess (v : Reading) (l : Limits) (f : File) (e : Item Delivery) (ys : List (Item Delivery))
    (xs : List (Item Ask)) (t : Moment) :=
  if scope f e ys xs t then
    (routed v f e (before t ys) t).map (rights l f.bond e (before t xs))
  else none

theorem recorded (v l f e ys xs t z) : assess v l f e ys xs t=some z ↔
    scope f e ys xs t=true ∧
    ∃ a, Accounted v f e (before t ys) t a ∧ rights l f.bond e (before t xs) a=z := by
  simp only [assess,←routed_iff]
  split
  · next h => simp [h,Option.map_eq_some']
  · next h => simp [h]

theorem effect (v l f e ys xs t z) (ok : assess v l f e ys xs t=some z) :
    let asked := ∃ x∈before t xs, Relevant f.bond e x
    let applies := l.agreement=false ∧ l.usage=false ∧ l.nature=false
    (z.entitled=true ↔ applies) ∧ (z.asked=true ↔ asked) ∧
    (z.answerDue=true ↔ asked ∧ applies) ∧ (z.bearsRisk=true ↔ ¬asked ∧ applies) := by
  obtain ⟨_,a,_,rfl⟩ := (recorded ..).mp ok
  simp only [rights,ask_iff,provide_iff,risk_iff,←Bool.not_eq_true,request,true_and]

theorem outcome (v l f e ys xs t z) (ok : assess v l f e ys xs t=some z) :
    Accounted v f e (before t ys) t z.account ∧
    z.account.credited+z.account.extra≤e.what.units ∧
    ∀ d, z.claim=some d ↔ 0<z.account.openAmount ∧
      d=⟨f.bond.creditor,f.bond.debtor,f.bond.conduct,f.bond.object,z.account.openAmount⟩ := by
  obtain ⟨_,a,h,rfl⟩ := (recorded ..).mp ok
  exact ⟨h,noDuplicate _ _ _ _ _ _ ((routed_iff ..).mpr h),remains _ _⟩

theorem sameMoney (v l l' f e ys xs xs' t z z')
    (a : assess v l f e ys xs t=some z) (b : assess v l' f e ys xs' t=some z') :
    z.account=z'.account ∧ z.claim=z'.claim := by
  obtain ⟨_,a,x,rfl⟩ := (recorded ..).mp a
  obtain ⟨_,b,y,rfl⟩ := (recorded ..).mp b
  have same := Option.some.inj (((routed_iff ..).mpr x).symm.trans ((routed_iff ..).mpr y))
  cases same
  exact ⟨rfl,rfl⟩
end Dogma.Verification.Request
