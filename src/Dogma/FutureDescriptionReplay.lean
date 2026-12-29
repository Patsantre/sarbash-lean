import Dogma.FutureIdentityTransfer



set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 46000
set_option synthInstance.maxSize 5000

namespace Dogma.Cession.Prospect.FutureDescription.Replay
open Dogma.Cession.Prospect.Named.General.Sums
open Dogma.Cession.Prospect.Individual
open Dogma.Cession.Prospect.Factory (Contract bill)

def day (n : Nat) : Moment := ⟨n,0⟩
def terms (t : Moment) (wait : Option Moment := none) : Agreement :=
  {id:=91,seller:=3,buyer:=6,agreed:=t,waitUntil:=wait}
def item (k d n : Nat) (t due : Moment) (party := 2) : Contract :=
  ⟨100+k,d,t,⟨k,94,3,party,1,n,due⟩⟩
def known (xs : List Sale) (ps : Live.Payments := []) : Book := ⟨xs,ps,true⟩
def seller : Description := {seller:=3}
def contract (id : Nat) : Description := {seller:=3,deal:=some id}
def price (n : Nat) : Description := {seller:=3,quantity:=some n}
def coordinatesOf (z : Sale × Outcome) :=
  (z.1.right.b.deal,z.1.right.b.key,z.2.acquired.date,z.2.part.acquired.b.units,z.2.part.prior.b.units)
def choice (w : Clause) (j : Book) (cut : Moment) (n := 60) (m := Method.described)
    (b := Boundary.strict) :=
  (choose b m w j cut (day 25) true n).map coordinatesOf

def pay (k d debtor n : Nat) (t : Moment) (i : Nat) : Item Delivery :=
  ⟨i,d,t,⟨k,debtor,3,.money 1,n⟩⟩


def x := bill (item 41 7 60 (day 5) (day 15))
def rival := bill (item 42 8 60 (day 6) (day 15))
def now := terms (day 1)
def wait8 := terms (day 1) (some (day 8))
def future (a : Agreement) (d : Description) (t : Moment) (s := Stage.birth) : Clause :=
  ⟨a,d,.one,.nominal,t,s,.future,.live⟩
def pickAtBirth := future wait8 (price 60) (day 5)
def pickAtMove := future wait8 (price 60) (day 8) .transfer
def later60 := some (7,41,day 8,60,0)
def oneSale := known [x]
def twoSales := known [x,rival]
def payment (n t : Nat) := pay 41 7 2 n (day t) 72
def withCash (n t : Nat) := known [x] [payment n t]
def clauseId (id : Nat) := future wait8 (contract id) (day 8) .transfer
def registration (atBirth : Bool) (fixed seen : Nat) :=
  let f := if atBirth then Named.At.birth (day 5) else Named.At.transfer
  (Named.take f wait8 (contract 7) [x,rival] x (.byEntry 41 (day fixed) (day 9))
    (day 8) (day seen) true true [payment 12 7] 60).map fun u =>
      (u.atStart.date,u.acquired.date,u.part.acquired.b.units)

theorem agreementAndDates :
    choice (clauseId 7) twoSales (day 8) = later60 ∧
    choice (clauseId 8) twoSales (day 8) = some (8,42,day 8,60,0) ∧
    choice (clauseId 9) twoSales (day 8) = none ∧
    choice pickAtBirth twoSales (day 8) = later60 ∧
    choice pickAtMove twoSales (day 8) = none ∧
    choice {pickAtMove with date:=day 7} oneSale (day 8) = none ∧
    registration true 5 8 = none ∧ registration true 5 9 = some (day 5,day 8,48) ∧
    registration true 6 9 = none ∧ registration false 6 9 = some (day 5,day 8,48) ∧
    registration false 8 9 = some (day 5,day 8,48) ∧ registration false 9 9 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Prospect.FutureDescription.Replay
