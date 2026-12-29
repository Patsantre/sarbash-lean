import Dogma.BackingEnd
import Obligations.SecurityPayment
set_option autoImplicit false
namespace Dogma.Reserve
open Obligations.SecurityPayment (Asset Debt Terms Basis)
abbrev Thing := Asset Key
abbrev Claim := Debt Key Person
inductive Reading where | exercise | automatic deriving DecidableEq, Repr
inductive Illustration where | independent | nested deriving DecidableEq, Repr

structure Pact where
  agreed : Bool
  deal : Deal
  giver : Person
  holder : Person
  asset : Thing
  debt : Key
  event : Key
  untilDay : Moment
  deriving DecidableEq
structure Wire where
  deal : Deal
  payer : Person
  payee : Person
  asset : Thing
  time : Moment
  sent : Nat
  deriving DecidableEq
structure Trigger where
  deal : Deal
  event : Key
  atTime : Moment
  deriving DecidableEq
structure Order where
  deal : Deal
  debt : Key
  author : Person
  atTime : Moment
  setoffLetter : Bool
  deriving DecidableEq

def admitted : Thing → Bool
  | .individual _ => false
  | _ => true
def eligible : Thing → Basis → Bool
  | .money _,.delivery => false
  | .money _,_ => true
  | .individual _,_ => false
  | _,.delivery => true
  | _,_ => false

def matchClaim (s : Pact) (x : Claim) :=
  x.id==s.debt && x.debtor==s.giver && x.creditor==s.holder && x.asset==s.asset &&
    eligible x.asset x.basis

def asTerms (s : Pact) : Terms Key Person :=
  {id:=s.deal,giver:=s.giver,holder:=s.holder,asset:=s.asset,starts:=⟨0,0⟩,initial:=0,rules:=[]}
theorem sameBasis (s : Pact) (x : Claim) :
    matchClaim s x = (x.id==s.debt && Obligations.SecurityPayment.eligibleDebt (asTerms s) x) := by
  cases x with
  | mk i p q a n b => cases a <;> cases b <;>
      apply Bool.eq_iff_iff.mpr <;>
      simp [matchClaim,asTerms,Obligations.SecurityPayment.eligibleDebt,eligible,Bool.and_eq_true,and_assoc]

def given (s : Pact) (f : Wire) (t : Moment) :=
  s.agreed && s.giver != s.holder && admitted s.asset && f.deal==s.deal &&
    f.payer==s.giver && f.payee==s.holder && f.asset==s.asset &&
    f.time.through t && f.time.through s.untilDay && decide (0<f.sent)
theorem given_iff (s f t) :
    given s f t=true ↔ s.agreed=true ∧ s.giver≠s.holder ∧ admitted s.asset=true ∧
    f.deal=s.deal ∧ f.payer=s.giver ∧ f.payee=s.holder ∧ f.asset=s.asset ∧
    f.time.through t=true ∧ f.time.through s.untilDay=true ∧ 0<f.sent := by
  simp [given,Bool.and_eq_true,and_assoc]
def ordinary (s : Pact) (f : Wire) (t : Moment) :=
  if given s f t then some (s.holder,s.giver,0,false,false) else none
theorem belongs (s f t a b n x y) :
    ordinary s f t=some (a,b,n,x,y) ↔ given s f t=true ∧
      s.holder=a ∧ s.giver=b ∧ 0=n ∧ false=x ∧ false=y := by
  cases h : given s f t <;> simp [ordinary,h]

def occurs (s : Pact) (f : Wire) (e : Trigger) (t : Moment) :=
  e.deal==s.deal && e.event==s.event && e.atTime.inside f.time s.untilDay &&
    e.atTime.through t
def acts (s : Pact) (e : Trigger) (t : Moment) (a : Order) :=
  a.deal==s.deal && a.debt==s.debt && a.author==s.holder && a.atTime.inside e.atTime t
theorem letter (s e t a k) : acts s e t {a with setoffLetter:=k} = acts s e t a := rfl

def enables (r : Reading) (s : Pact) (e : Trigger) (t : Moment) (a : Option Order) :=
  r==Reading.automatic || a.any (acts s e t)
def allows (v : Illustration) (x : Claim) (lossProven : Bool) :=
  v==Illustration.independent || x.basis != Basis.penalty || lossProven

structure File where
  pact : Pact
  funding : Wire
  due : Claim
  born : Moment
  loss : Bool
  trigger : Trigger
  instruction : Option Order
  deriving DecidableEq

def covered (r : Reading) (v : Illustration) (x : File) (t : Moment) :=
  given x.pact x.funding t && matchClaim x.pact x.due &&
    occurs x.pact x.funding x.trigger t && x.born.through x.trigger.atTime &&
    allows v x.due x.loss && enables r x.pact x.trigger t x.instruction

def Used (r : Reading) (v : Illustration) (x : File) (t : Moment) :=
  let s := x.pact
  let w := x.funding
  let d := x.due
  let e := x.trigger
  given s w t=true ∧ d.id=s.debt ∧ d.debtor=s.giver ∧ d.creditor=s.holder ∧
    d.asset=s.asset ∧ eligible d.asset d.basis=true ∧
    e.deal=s.deal ∧ e.event=s.event ∧ w.time.through e.atTime=true ∧
    e.atTime.through s.untilDay=true ∧ e.atTime.through t=true ∧
    x.born.through e.atTime=true ∧
    (v=.independent ∨ d.basis≠.penalty ∨ x.loss=true) ∧
    (r=.automatic ∨ ∃ a, x.instruction=some a ∧ a.deal=s.deal ∧
      a.debt=s.debt ∧ a.author=s.holder ∧ e.atTime.through a.atTime=true ∧ a.atTime.through t=true)

theorem covered_iff (r v x t) : covered r v x t=true ↔ Used r v x t := by
  cases x with
  | mk s w d b l e h =>
    cases h <;> simp [covered,Used,matchClaim,occurs,allows,enables,acts,Option.any,Moment.inside,
      Bool.and_eq_true,and_assoc,or_assoc]

def draw (r v x t) := if covered r v x t then min x.funding.sent x.due.amount else 0
theorem draw_iff (r v x t n) (pos : 0<n) :
    draw r v x t=n ↔ Used r v x t ∧ min x.funding.sent x.due.amount=n := by
  rw [← covered_iff]; cases h : covered r v x t <;> simp [draw,h,Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)]

end Dogma.Reserve
