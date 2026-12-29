import Dogma.PriceTrials


set_option autoImplicit false
namespace Dogma.Injury.Production
open Obligations.Damages (Trading)
structure Slot where
  customer : Person
  equipment : Key
  start : Moment
  stop : Moment
  deriving DecidableEq, Repr

structure Asset where
  holder : Person
  equipment : Key
  fromTime : Moment
  untilTime : Moment
  operable : Bool
  known : Moment
  accepted : Bool
  deriving DecidableEq, Repr

structure Pact where
  customer : Person
  partner : Person
  equipment : Key
  signed : Moment
  expires : Moment
  known : Moment
  accepted : Bool
  deriving DecidableEq, Repr

def use (z : Slot) (s : Moment) (a : Asset) (d : Pact) :=
  d.customer==z.customer && d.partner==a.holder && d.equipment==a.equipment &&
    d.signed.through z.start && z.stop.through d.expires && d.signed.through d.known &&
    d.known.through s && d.accepted

def accessible (z : Slot) (s : Moment) (xs : List Pact) (a : Asset) :=
  z.start.earlier z.stop && z.stop.through s && a.fromTime.through z.start &&
    z.stop.through a.untilTime && a.operable && a.equipment==z.equipment &&
    a.known.through s && a.accepted &&
    (a.holder==z.customer || xs.any (use z s a))

def capable (z s xs) (ys : List Asset) := ys.any (accessible z s xs)
theorem source (z s xs ys) : capable z s xs ys=true ↔
    ∃ a ∈ ys, z.start.earlier z.stop=true ∧ z.stop.through s=true ∧
      a.fromTime.through z.start=true ∧ z.stop.through a.untilTime=true ∧
      a.operable=true ∧ a.equipment=z.equipment ∧ a.known.through s=true ∧ a.accepted=true ∧
      (a.holder=z.customer ∨ ∃ d ∈ xs, d.customer=z.customer ∧ d.partner=a.holder ∧
       d.equipment=a.equipment ∧ d.signed.through z.start=true ∧ z.stop.through d.expires=true ∧
       d.signed.through d.known=true ∧ d.known.through s=true ∧ d.accepted=true) := by
  simp [capable,accessible,use,List.any_eq_true,and_assoc]

def produced (z s xs ys) (exhaustive : Bool) (t : Trading) :=
  if capable z s xs ys then some t.shortfall
  else if exhaustive && z.start.earlier z.stop && z.stop.through s then some 0 else none

theorem positive (z s xs ys e t n) (p : n>0) :
    produced z s xs ys e t=some n ↔ capable z s xs ys=true ∧
      Value.reaches t n ∧ ∀ k, Value.reaches t k → n≤k := by
  rw [← Value.exact]
  cases h : capable z s xs ys <;> simp [produced,h]
  exact fun _ _ _ => Ne.symm (Nat.ne_of_gt p)

def sheet (t : Trading) (can : Bool) : List Nat :=
  let n := Value.profit .feasible t can 0
  let due := (Value.calculate 0 n 0 0).owing
  [n,due,(decide (due>0)).toNat]

theorem balance (t can) : sheet t can=
    let n := if can then t.shortfall else 0
    [n,n,(decide (n>0)).toNat] := by
  cases can <;> simp [sheet,Value.profit,Value.calculate]
theorem saving (a b x y : Nat) (d : a+x>b+y) :
    (Trading.mk a b y x).shortfall + b + y=a+x := by
  simp [Trading.shortfall]; omega

namespace Trials
open Redress.Fault.Trials (day)
def job : Slot := ⟨5,11,day 3,day 6⟩
def ally : Pact := ⟨5,8,11,day 2,day 6,day 7,true⟩
def lathe : Asset := ⟨8,11,day 3,day 6,true,day 6,true⟩
def business := Trading.mk 100 30 50 10
def result (xs ys e d) := produced job (day d) xs ys e business
theorem own_or_partner :
    result [] [] true 7=some 0 ∧ result [ally] [] true 7=some 0 ∧
    result [] [lathe] true 7=some 0 ∧ result [ally] [lathe] true 7=some 30 ∧
    result [] [{lathe with holder:=5}] true 7=some 30 ∧
    result [ally] [lathe] false 6=none ∧ result [ally] [lathe] false 7=some 30 ∧
    result [{ally with accepted:=false}] [lathe] false 7=none ∧
    result [{ally with signed:=day 4}] [lathe] true 7=some 0 ∧
    result [ally] [{lathe with untilTime:=day 5}] true 7=some 0 ∧
    result [ally] [{lathe with equipment:=12}] true 7=some 0 ∧
    result [ally] [{lathe with holder:=9}] true 7=some 0 ∧
    sheet business true=[30,30,1] ∧ sheet ⟨100,100,0,10⟩ true=[10,10,1] ∧
    sheet ⟨100,100,50,10⟩ true=[0,0,0] ∧ sheet business false=[0,0,0] := by decide
end Trials
end Dogma.Injury.Production
