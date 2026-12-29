import Dogma.NegativeTrials
import Obligations.CoverDamages


set_option autoImplicit false
namespace Dogma.Injury.Replace
open Redress

structure Contract where
  duty : Bond
  venue : Venue.Case
  stopped : Moment
  known : Moment
  early : Bool
  incident : Option Moment
  caused : Evidence
  currency : Key
  each : Nat
  deriving DecidableEq, Repr

def named : Object → Bool
  | .thing _ | .work _ | .service _ => true
  | _ => false
def supported (v : Reading) (c : Contract) :=
  c.duty.basis==Ground.agreement && c.duty.conduct==Mode.doAct &&
  c.duty.debtor != c.duty.creditor && c.venue.claim==c.duty &&
    (named c.duty.object || v==.explanation)

def history (c : Contract) (cut seen : Moment) :=
  c.venue.born.through c.stopped &&
    c.incident.all (fun u => u.inside c.venue.born c.stopped) &&
    c.stopped.through c.known && c.known.through seen && c.stopped.through cut && cut.through seen
def test (c : Contract) :=
  c.early && c.caused==.yes && c.incident.any (fun u => u.inside c.venue.born c.stopped)

inductive Context where | full | isolated deriving DecidableEq, Repr
def marketAvailable (v : Context) (c : Contract) :=
  v==.isolated || test c
theorem origin (c) : test c=true ↔
    c.early=true ∧ c.caused=.yes ∧ ∃ u, c.incident=some u ∧ c.venue.born.through u=true ∧ u.through c.stopped=true := by
  cases h : c.incident <;> simp [test,h,and_assoc,Option.any,Moment.inside]
theorem disputed (c) :
    (marketAvailable .isolated c=true ∧ marketAvailable .full c=false) ↔
      ¬(c.early=true ∧ c.caused=.yes ∧ ∃ u, c.incident=some u ∧ c.venue.born.through u=true ∧ u.through c.stopped=true) := by
  simp [← origin,marketAvailable]

theorem chronology (c u s) : history c u s=true ↔
    c.venue.born.through c.stopped=true ∧
    (∀ d, c.incident=some d → c.venue.born.through d=true ∧ d.through c.stopped=true) ∧
    c.stopped.through c.known=true ∧ c.known.through s=true ∧ c.stopped.through u=true ∧
    u.through s=true := by
  cases h : c.incident <;> simp [history,h,Option.all,Moment.inside,and_assoc]

structure Target where
  deal : Deal
  key : Key
  product : Object
  deriving Repr, DecidableEq

def target (c : Contract) : Target := ⟨c.duty.deal,c.duty.key,c.duty.object⟩

def alike : Object → Object → Bool
  | .thing _,.thing _ | .work _,.work _ | .service _,.service _ => true
  | x,y => x==y

structure NewDeal where
  victim : Person
  seller : Person
  contract : Deal
  source : Key
  oldDeal : Deal
  before : Object
  product : Object
  agreed : Moment
  known : Moment
  comparable : Evidence
  replaces : Evidence
  currency : Key
  qty : Nat
  each : Nat
  deriving Repr, DecidableEq
inductive Timing where | subsequent | fromBreach deriving Repr, DecidableEq

def whenMade (a : Timing) (c : Contract) (d : NewDeal) :=
  match a with
  | .subsequent => c.stopped.through d.agreed
  | .fromBreach => c.incident.any (fun u : Moment => u.through d.agreed)
def alternative (a : Timing) (c : Contract) (d : NewDeal) (cut seen : Moment) :=
  d.source==c.duty.key && d.contract != c.duty.deal &&
    d.victim==c.duty.creditor && d.seller != d.victim && d.seller != c.duty.debtor &&
    d.currency==c.currency && decide (0<d.qty) && decide (d.qty≤c.duty.units) &&
    d.replaces==.yes && d.comparable==.yes && d.agreed.through cut &&
    d.agreed.through d.known && d.known.through seen && whenMade a c d && d.oldDeal==c.duty.deal &&
    d.before==c.duty.object && alike d.before d.product
theorem concrete (a c d u s) : alternative a c d u s=true ↔
    d.source=c.duty.key ∧ d.contract≠c.duty.deal ∧ d.victim=c.duty.creditor ∧
      d.seller≠d.victim ∧ d.seller≠c.duty.debtor ∧ d.currency=c.currency ∧
      0<d.qty ∧ d.qty≤c.duty.units ∧ d.replaces=.yes ∧ d.comparable=.yes ∧
      d.agreed.through u=true ∧ d.agreed.through d.known=true ∧ d.known.through s=true ∧
      whenMade a c d=true ∧ d.oldDeal=c.duty.deal ∧ d.before=c.duty.object ∧
      alike d.before d.product=true := by
  simp [alternative,and_assoc]

inductive Direction where | buyer | seller | distance deriving Repr, DecidableEq
def gap (a : Direction) (old now fees : Nat) :=
  match a with
  | .buyer => now+fees-old
  | .seller => old+fees-now
  | .distance => now+fees-old+(old-(now+fees))
theorem extra (n p f k) :
    gap .buyer n p f=k ↔ (k=0 ∧ p+f≤n) ∨ (0<k ∧ k+n=p+f) := by
  simp [gap]; omega
theorem cheaper (n p f) :
    gap .buyer n p f≠gap .distance n p f ↔ p+f<n := by simp [gap]; omega

inductive Pool where | group | independent deriving DecidableEq, Repr
def sum (v : Pool) (old qty money extra price fee : Nat) :=
  match v with
  | .group => gap .buyer ((qty+extra)*old) (money+extra*price) (extra*fee)
  | .independent => gap .buyer (qty*old) money 0 +
      gap .buyer (extra*old) (extra*price) (extra*fee)
theorem compare (o q x e y f) :
    sum .group o q x e y f≤sum .independent o q x e y f := by
  simp [sum,gap,Nat.add_mul]; omega
theorem cross (o q x e y f) :
    sum .group o q x e y f<sum .independent o q x e y f ↔
      (x<q*o ∧ e*o<e*y+e*f) ∨ (q*o<x ∧ e*y+e*f<e*o) := by
  simp [sum,gap,Nat.add_mul]; omega
end Dogma.Injury.Replace
