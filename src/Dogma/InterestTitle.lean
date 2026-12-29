import Dogma.CurrencyGap
import Dogma.AmountTerms



set_option autoImplicit false
namespace Dogma.Interest

inductive Activity where | commercialCompany | individualBusiness | household | other
  deriving Repr, DecidableEq

def business (s : Activity) := s == .commercialCompany || s == .individualBusiness

inductive Setting where | price | loan | securityDeposit | other
  deriving Repr, DecidableEq

inductive Term where | silent | includeFee | excludeFee | unknown
  deriving Repr, DecidableEq

structure Relation where
  bond : Bond
  debtor : Activity
  creditor : Activity
  purpose : Setting
  law : Term := .silent
  contract : Term := .silent
  deriving Repr, DecidableEq

inductive Scope where | citation | businessAssumption | agreementPreferred
  deriving Repr, DecidableEq

inductive Title where
  | outsideMoney | insufficient | conflict | excluded | specialLaw | specialContract
  | both | exceptDeposit | outsideClass | agreementNeeded | companies | commercialAssumption
  deriving Repr, DecidableEq

def liable : Title → Bool
  | .specialContract | .specialLaw | .both | .companies | .commercialAssumption => true
  | _ => false

def monetary (c : Relation) :=
  c.bond.conduct == .doAct && Foreign.money c.bond.object

def provides (c : Relation) :=
  c.law == .includeFee || c.contract == .includeFee

def rejects (c : Relation) :=
  c.law == .excludeFee || c.contract == .excludeFee

def firms (c : Relation) :=
  c.debtor == .commercialCompany && c.creditor == .commercialCompany

def bothInBusiness (c : Relation) := business c.debtor && business c.creditor



def title (v : Scope) (c : Relation) : Title :=
  if !monetary c then .outsideMoney
  else if c.law == .unknown || c.contract == .unknown then .insufficient
  else if rejects c then if provides c then .conflict else .excluded
  else if c.law == .includeFee then
    if c.contract == .includeFee then .both else .specialLaw
  else if c.contract == .includeFee then .specialContract
  else if c.purpose == .securityDeposit then .exceptDeposit
  else match v with
  | .citation => if firms c then .companies else .outsideClass
  | .businessAssumption => if bothInBusiness c then .commercialAssumption else .outsideClass
  | .agreementPreferred => .agreementNeeded

def Class (v : Scope) (c : Relation) :=
  match v with
  | .citation => c.debtor = Activity.commercialCompany ∧ c.creditor = Activity.commercialCompany
  | .businessAssumption => business c.debtor = true ∧ business c.creditor = true
  | .agreementPreferred => False

def Ordinary (v : Scope) (c : Relation) :=
  c.law = .silent ∧ c.contract = .silent ∧ c.purpose ≠ .securityDeposit ∧ Class v c

def Positive (v : Scope) (c : Relation) :=
  c.bond.conduct = .doAct ∧ (∃ k, c.bond.object = .money k) ∧
    c.law ≠ .unknown ∧ c.contract ≠ .unknown ∧ c.law ≠ .excludeFee ∧
    c.contract ≠ .excludeFee ∧
    (c.law = .includeFee ∨ c.contract = .includeFee ∨ Ordinary v c)

theorem monetary_iff (c : Relation) : monetary c = true ↔
    c.bond.conduct = .doAct ∧ ∃ k, c.bond.object = .money k := by
  simp [monetary,Foreign.money_iff]

theorem general_iff (v : Scope) (c : Relation) (u : c.law = .silent) (w : c.contract = .silent) :
    liable (title v c) = true ↔ monetary c = true ∧ Ordinary v c := by
  unfold title
  by_cases dep : c.purpose = .securityDeposit
  · cases monetary c <;> simp [u,w,dep,provides,rejects,liable,Ordinary]
  · cases v <;> cases monetary c <;> simp [u,w,dep,provides,rejects,Ordinary,
      Class,firms,bothInBusiness]
    all_goals try split
    all_goals simp_all [liable]

theorem title_iff (v : Scope) (c : Relation) : liable (title v c) = true ↔ Positive v c := by
  unfold Positive
  rw [← and_assoc,← monetary_iff]
  by_cases g : c.law = .silent ∧ c.contract = .silent
  · rw [general_iff v c g.1 g.2]; simp [g.1,g.2]
  · unfold title Ordinary rejects provides
    cases e : c.law <;> cases a : c.contract <;> cases monetary c <;>
      simp [e,a,liable] at *

theorem company_iff (c : Relation) : title .citation c = .companies ↔
    monetary c = true ∧ Ordinary .citation c := by
  unfold title Ordinary rejects provides
  by_cases u : c.law = .silent ∧ c.contract = .silent
  · cases monetary c <;> simp [u.1,u.2,Class,firms]
    split <;> simp_all [Class,firms]
  · cases e : c.law <;> cases a : c.contract <;> cases monetary c <;> simp [e,a] at *

inductive Join where | both | either
  deriving Repr, DecidableEq

def expectFree (j : Join) (law contract : Bool) : Bool :=
  match j with
  | .both => !(law && contract)
  | .either => !(law || contract)

theorem home_iff (j : Join) (l a : Bool) : expectFree j l a = true ↔
    (j = .both ∧ (l = false ∨ a = false)) ∨ (j = .either ∧ l = false ∧ a = false) := by
  cases j <;> cases l <;> cases a <;> decide

inductive Strategy where | builtIn | attracts | normal
  deriving Repr, DecidableEq

def priceRisk (s : Strategy) (cash deferred explicitFee : Nat) :=
  (s == .builtIn && decide (cash < deferred) && decide (0 < explicitFee), s == .attracts)

theorem premium (s : Strategy) (cash delayed fee : Nat) :
    (priceRisk s cash delayed fee).1 = true ↔ s = .builtIn ∧ cash < delayed ∧ 0 < fee := by
  simp [priceRisk,and_assoc]

inductive CreditKind where | advance | prepayment | deferment | instalments | other
  deriving Repr, DecidableEq
inductive Transfer where | money | fungible | individual | none
  deriving Repr, DecidableEq

def mayStipulate (t : Transfer) (toOwnership barred : Bool) (_k : CreditKind) :=
  toOwnership && (t == .money || t == .fungible) && !barred

theorem credit_iff (t : Transfer) (o b : Bool) (k : CreditKind) :
    mayStipulate t o b k = true ↔ o = true ∧ (t = .money ∨ t = .fungible) ∧ b = false := by
  simp [mayStipulate,and_assoc]

def sale (party : Activity) : Relation :=
  {bond:=Amount.loan 100,debtor:=party,creditor:=party,purpose:=.price}
def deal := sale .commercialCompany
def kept := {deal with purpose:=.securityDeposit}

theorem scope :
    title .citation deal = .companies ∧
    title .citation (sale .individualBusiness) = .outsideClass ∧
    title .businessAssumption (sale .individualBusiness) = .commercialAssumption ∧
    title .citation {deal with creditor:=.individualBusiness} = .outsideClass ∧
    title .agreementPreferred deal = .agreementNeeded ∧
    title .citation {deal with law:=.excludeFee} = .excluded ∧
    title .citation {deal with contract:=.excludeFee} = .excluded ∧
    title .citation {deal with law:=.unknown} = .insufficient ∧
    title .citation {deal with bond:={deal.bond with object:=.thing 1}} = .outsideMoney ∧
    title .citation {deal with law:=.excludeFee,contract:=.includeFee} = .conflict ∧
    title .citation kept = .exceptDeposit ∧
    title .citation {kept with contract:=.includeFee} = .specialContract := by
  repeat' first | apply And.intro | rfl

theorem distinction :
    expectFree .both false true = true ∧ expectFree .either false true = false ∧
    title .citation {sale .household with contract:=.includeFee} = .specialContract ∧
    priceRisk .builtIn 100 110 11 = (true,false) ∧
    priceRisk .builtIn 100 110 0 = (false,false) ∧
    priceRisk .attracts 100 100 0 = (false,true) ∧
    mayStipulate .money true false .advance = true ∧
    mayStipulate .money true false .prepayment = true ∧
    mayStipulate .fungible true false .deferment = true ∧
    mayStipulate .money true false .instalments = true ∧
    mayStipulate .individual true false .other = false ∧
    mayStipulate .money true true .deferment = false := by
  repeat' first | apply And.intro | rfl

end Dogma.Interest
