import Dogma.PastDue


set_option autoImplicit false
namespace Dogma.Overdue
open Dogma.Interest (Schedule accrue InterestDue)
inductive Instrument where
  | retailDeposit | businessDeposit | privateLoan | key
  deriving DecidableEq, Repr
structure Publication where
  market : Nat
  issuer : Bool
  product : Instrument
  currency : Key
  lo : Nat
  hi : Nat
  known : Nat
  rate : Nat
  deriving DecidableEq, Repr
structure Forum where
  creditor : Person
  home : Venue.Link
  deriving DecidableEq, Repr
inductive Policy where
  | book
  | byCredit (premium : Nat)
  | historicalTest
  deriving DecidableEq, Repr

def rightMarket (g : Policy) (place : Nat) (q : Publication) :=
  match g with
  | .book => q.market==place && q.issuer && q.product==Instrument.retailDeposit
  | .byCredit _ => q.market==place && q.product==Instrument.privateLoan
  | .historicalTest => q.product==Instrument.key
def surcharge : Policy → Nat | .byCredit n => n | _ => 0
def appliesRate (b : Bond) (z : Forum) (g : Policy) (d s : Nat) (q : Publication) :=
  b.creditor==z.creditor && b.object==Object.money q.currency &&
    rightMarket g z.home.address q && decide (q.lo≤d ∧ d≤q.hi ∧ q.known≤s ∧ d≤s)
def curve (b z g d s) (xs : List Publication) :=
  ((xs.filter (appliesRate b z g d s)).map fun q => q.rate+surcharge g)
def published (b : Bond) (z : Forum) (g : Policy) (s : Nat) (xs : List Publication) : Schedule := fun d => Injury.Replace.unique (curve b z g d s xs)

theorem required (b z d s xs n) :
    n ∈ curve b z .book d s xs ↔
    ∃ q ∈ xs, b.creditor=z.creditor ∧ b.object=.money q.currency ∧
      q.market=z.home.address ∧ q.issuer=true ∧ q.product=.retailDeposit ∧
      q.lo≤d ∧ d≤q.hi ∧ q.known≤s ∧ d≤s ∧ q.rate=n := by
  simp [curve,List.mem_map,List.mem_filter,appliesRate,rightMarket,surcharge,and_assoc]
theorem confirmed (b z g d s xs n) :
    published b z g s xs d=some n ↔ n ∈ curve b z g d s xs ∧
      ∀ m ∈ curve b z g d s xs, m=n :=
  Injury.Replace.price_iff _ _

structure Special where
  source : Origin
  debt : Bond
  first : Nat
  last : Nat
  known : Nat
  justified : Evidence
  rate : Nat
  deriving Repr, DecidableEq

def selection (b : Bond) (s : Nat) (x : Option Special) (fallback : Schedule) : Schedule :=
  fun d => match x with
  | none => fallback d
  | some u =>
    if u.debt != b || u.source==Origin.act || d<u.first || u.last<d then fallback d
    else if s<u.known || s<d then none
    else match u.justified with
      | .yes => some u.rate
      | .no => fallback d
      | _ => none

theorem overrides (b s) (u : Special) (f : Schedule) (d) (h : u.justified=Evidence.yes)
    (k : f d≠some u.rate) :
    selection b s (some u) f d=some u.rate ↔ u.debt=b ∧ u.source≠.act ∧
      u.first≤d ∧ d≤u.last ∧ u.known≤s ∧ d≤s := by
  by_cases y : u.debt=b <;> by_cases z : u.source=.act <;> simp [selection,h,k,y,z]
  split <;> rename_i a
  · simp [k]; omega
  split <;> simp <;> omega

def scale (days : Nat) (frequency : Nat → Nat) (r : Schedule) : Schedule :=
  fun d => if 0<days ∧ 0<frequency d ∧ days%frequency d=0 then
    (r d).map fun n => n*(days/frequency d)
  else none
def price (p r : Schedule) (d n days : Nat) (frequency : Nat → Nat) := do
  let sum ← accrue p (scale days frequency r) d n
  Interest.roundHalfUp sum (10000*days)

theorem computed (p r d n y f x) :
    price p r d n y f=some x ↔
      ∃ k, InterestDue p (scale y f r) d n k ∧ 0<10000*y ∧
        x*(10000*y)≤k+10000*y/2 ∧ k+10000*y/2<(x+1)*(10000*y) := by
  simp only [price,bind,Option.bind_eq_some,Interest.accrue_iff,Interest.rounding_iff]

theorem block (p r d n x) (h : ∀ i, d≤i → i<d+n → Interest.One p r i x) :
    accrue p r d n=some (n*x) := by
  induction n generalizing d with
  | zero => simp [accrue]
  | succ n ih =>
    have a := (Interest.day_iff ..).mpr (h d (by omega) (by omega))
    have b := ih (d+1) (fun i l u => h i (by omega) (by omega))
    simp [accrue,a,b,Nat.succ_mul,Nat.add_comm]
end Dogma.Overdue
