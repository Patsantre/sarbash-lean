import Dogma.DemandTime



set_option autoImplicit false
namespace Dogma.Early
open DemandTime

inductive Scope where | both | either
  deriving DecidableEq, Repr
inductive Loan where | illustration | exception
  deriving DecidableEq, Repr
inductive Signal where | yes | no | clash
  deriving DecidableEq, Repr

structure Rule where
  debt : Key
  source : Source
  allow : Bool
  deriving Repr, DecidableEq

structure Setting where
  claim : Bond
  debtorBusiness : Bool
  creditorBusiness : Bool
  rules : List Rule
  interestFreeLoan : Bool := false
  deriving Repr, DecidableEq

def business (s : Scope) (x : Setting) :=
  match s with
  | .both => x.debtorBusiness && x.creditorBusiness
  | .either => x.debtorBusiness || x.creditorBusiness

def Trade (s : Scope) (x : Setting) :=
  (s = .both ∧ x.debtorBusiness = true ∧ x.creditorBusiness = true) ∨
  (s = .either ∧ (x.debtorBusiness = true ∨ x.creditorBusiness = true))

theorem business_iff (s : Scope) (x : Setting) :
    business s x = true ↔ Trade s x := by cases s <;> simp [business,Trade]

def ground (special : Bool) (x : Setting) (answer : Bool) :=
  x.rules.any fun r => r.debt == x.claim.key && r.allow == answer &&
    (special || r.source != .habit)

def Grounded (special : Bool) (x : Setting) (answer : Bool) :=
  ∃ r ∈ x.rules, r.debt = x.claim.key ∧ r.allow = answer ∧
    (special = true ∨ r.source ≠ .habit)

theorem ground_iff (special : Bool) (x : Setting) (a : Bool) :
    ground special x a = true ↔ Grounded special x a := by
  simp [ground,Grounded,List.any_eq_true,and_assoc]

def admitEarly (special : Bool) (v : Loan) (x : Setting) :=
  ground special x true || (v == .exception && x.interestFreeLoan)

def decideTime (special : Bool) (v : Loan) (x : Setting) :=
  if ground special x false then
    if admitEarly special v x then Signal.clash else Signal.no
  else if !special || admitEarly special v x then Signal.yes else Signal.no

def Permit (special : Bool) (v : Loan) (x : Setting) :=
  Grounded special x true ∨ (v = .exception ∧ x.interestFreeLoan = true)

theorem positive_iff (s : Bool) (v : Loan) (x : Setting) :
    admitEarly s v x = true ↔ Permit s v x := by simp [admitEarly,Permit,ground_iff]

theorem decision_iff (s : Bool) (v : Loan) (x : Setting) :
    (decideTime s v x = .yes ↔ ¬Grounded s x false ∧ (s = false ∨ Permit s v x)) ∧
    (decideTime s v x = .clash ↔ Grounded s x false ∧ Permit s v x) ∧
    (decideTime s v x = .no ↔ ¬Permit s v x ∧ (s = true ∨ Grounded s x false)) := by
  simp only [decideTime,← positive_iff,← ground_iff]
  cases ground s x false <;> cases admitEarly s v x <;> cases s <;> decide

def right (s : Scope) (v : Loan) (x : Setting) := decideTime (business s x) v x

theorem special_iff (s : Scope) (x : Setting) (h : Trade s x) :
    right s .illustration x = .yes ↔ ¬Grounded true x false ∧ Grounded true x true := by
  simp only [right,(business_iff _ _).mpr h,(decision_iff _ _ _).1,Permit]
  simp

theorem usual_iff (s : Scope) (x : Setting) (h : ¬Trade s x) :
    right s .illustration x = .yes ↔ ¬Grounded false x false := by
  have e : business s x = false := by
    cases k : business s x <;> simp_all [← business_iff]
  simp [right,e,(decision_iff _ _ _).1]

theorem incompatible (x : Setting) (a : ¬Grounded false x false)
    (b : ¬Grounded true x true) :
    decideTime false .illustration x = .yes ∧ decideTime true .illustration x = .no ∧
      ¬∃ z, decideTime false .illustration x = z ∧ decideTime true .illustration x = z := by
  have p : decideTime false .illustration x = .yes := by simp [(decision_iff _ _ _).1,a]
  have q : decideTime true .illustration x = .no := by
    simp [(decision_iff _ _ _).2.2,Permit,b]
  simp [p,q]

inductive Response where | pending | accepted | refused
  deriving Repr, DecidableEq

structure Offer where
  act : Item Delivery
  start : Moment
  answer : Response
  noStorageProblem : Bool
  noOtherHarm : Evidence
  deriving Repr, DecidableEq

def earlier (x : Setting) (e : Offer) :=
  x.claim.direct e.act && e.act.what.units == x.claim.units && e.act.time.earlier e.start

def EarlyAct (x : Setting) (e : Offer) :=
  Qualifies x.claim e.act ∧ e.act.what.units = x.claim.units ∧ e.act.time.earlier e.start = true

theorem earlier_iff (x : Setting) (e : Offer) :
    earlier x e = true ↔ EarlyAct x e := by simp [earlier,EarlyAct,direct_iff,and_assoc]

def voluntary (x : Setting) (e : Offer) := earlier x e && e.answer == .accepted
def review (x : Setting) (e : Offer) :=
  earlier x e && e.answer == .refused && e.noStorageProblem && e.noOtherHarm == .yes

theorem receipt_iff (x : Setting) (e : Offer) :
    voluntary x e = true ↔ EarlyAct x e ∧ e.answer = .accepted := by
  simp [voluntary,earlier_iff]

theorem review_iff (x : Setting) (e : Offer) :
    review x e = true ↔ EarlyAct x e ∧ e.answer = .refused ∧
      e.noStorageProblem = true ∧ e.noOtherHarm = .yes := by
  simp [review,earlier_iff,and_assoc]



def duty (s : Scope) (v : Loan) (strengthen : Bool) (x : Setting) (e : Offer) :=
  earlier x e && (right s v x == .yes ||
     (strengthen && e.noStorageProblem && e.noOtherHarm == .yes))

theorem duty_iff (s : Scope) (v : Loan) (u : Bool) (x : Setting) (e : Offer) :
    duty s v u x e = true ↔ EarlyAct x e ∧ (right s v x = .yes ∨
      (u = true ∧ e.noStorageProblem = true ∧ e.noOtherHarm = .yes)) := by
  simp [duty,earlier_iff,and_assoc]

def cargo : Setting := ⟨{b with object:=.thing 8},true,true,[],false⟩
def offer : Offer := ⟨⟨1,2,⟨6,2⟩,⟨7,10,20,.thing 8,100⟩⟩,⟨8,1⟩,.refused,true,.yes⟩
def loan : Setting := {cargo with claim:=b,interestFreeLoan:=true}
def citizen := {loan with debtorBusiness:=false,creditorBusiness:=false}

theorem examples :
    right .both .illustration citizen = .yes ∧
    right .both .illustration loan = .no ∧ right .both .exception loan = .yes ∧
    right .both .illustration cargo = .no ∧
    right .both .illustration {cargo with rules:=[⟨7,.habit,true⟩]} = .yes ∧
    right .both .illustration {cargo with rules:=[⟨8,.habit,true⟩]} = .no ∧
    right .both .illustration {cargo with rules:=[⟨7,.terms,true⟩,⟨7,.law,false⟩]} = .clash ∧
    right .both .illustration {citizen with rules:=[⟨7,.habit,false⟩]} = .yes ∧
    right .both .illustration {citizen with rules:=[⟨7,.act,false⟩]} = .no ∧
    right .both .illustration {cargo with creditorBusiness:=false} = .yes ∧
    right .either .illustration {cargo with creditorBusiness:=false} = .no := by decide

theorem storage :
    review cargo offer = true ∧ duty .both .illustration false cargo offer = false ∧
    duty .both .illustration true cargo offer = true ∧
    review cargo {offer with noStorageProblem:=false} = false ∧
    review cargo {offer with noOtherHarm:=.unknown} = false ∧
    earlier cargo {offer with start:=⟨6,2⟩} = false ∧
    voluntary cargo offer = false ∧
    voluntary cargo {offer with answer:=.accepted} = true ∧
    review cargo {offer with answer:=.accepted} = false := by decide
end Dogma.Early
