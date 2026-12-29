import Dogma.IndemnityBound
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Indemnify.Title.Trials
open Indemnify.Trials (court commercial day window loss)
def works : Agreement :=
  {court with group:=commercial,risk:=.damage 8,target:=2,subject:=.own 10,rate:=.fraction 10000 none}
def file (cost claim : Nat) : File :=
  ⟨works,Indemnify.Trials.event works,{loss works 15 cost with unit:=27},
    ⟨⟨45,52,12,.injury,3,2,.doAct,.money 1,claim⟩,.ordinary,⟨day 8,some 11,some 12⟩⟩,
    12,27,true,true,true,none⟩
def old := file 100000 70000
def x := file 100 100
def fund (d p n : Nat) : Item Delivery := ⟨d*10+p,31,⟨d,p⟩,⟨7,1,2,.money 1,n⟩⟩
def pay (d p who n : Nat) : Item Delivery := ⟨d*10+p,52,⟨d,p⟩,⟨45,3,who,.money 1,n⟩⟩
def view (f p es d l) := review f p {window with cut:=⟨d,l⟩} es
def final (mode es) := view x mode es 16 9
def sample := [pay 9 0 2 10000,fund 12 0 35000,pay 14 0 2 5000,fund 16 0 40000]
def actor (k : Nat) := if k=1 then 1 else if k=2 then 2 else 3
def switched (k w : Nat) : File :=
  {old with original:={old.original with b:={old.original.b with debtor:=actor k}},wrongful:=w==1}
def trial (d k w : Nat) :=
  let f := switched k w
  if !sameCase f then some [1,0,0,0]
  else do
    let z ← view f .proportional sample d 0
    return [0,z.retained,z.moved,z.toVictim+z.toProvider]

theorem former :
    trial 11 0 1=some [0,60000,0,10000] ∧
    trial 12 0 1=some [0,25000,35000,10000] ∧
    trial 16 0 1=some [0,0,55000,15000] ∧
    trial 16 0 0=some [0,55000,0,15000] ∧
    trial 16 1 1=some [1,0,0,0] ∧ trial 16 2 0=some [1,0,0,0] := by
  repeat' first | apply And.intro | rfl

def payment := fund 10 1 40
def grant := assign x .proportional 100 (start x) payment
def course := [payment,pay 10 2 2 60,pay 10 3 1 40,pay 10 4 2 40]
theorem article :
    (grant.map fun z =>
        (z.acquired.b.key,z.acquired.b.debtor,z.acquired.b.creditor,z.acquired.b.units,
        z.prior.b.units,z.atDate))=some (45,3,1,40,60,⟨10,1⟩) ∧
    view x .proportional course 10 0=some ⟨100,0,0,0,0,0⟩ ∧
    view x .proportional course 10 1=some ⟨60,40,0,0,40,0⟩ ∧
    view x .proportional course 10 2=some ⟨0,40,60,0,40,0⟩ ∧
    view x .proportional course 10 3=some ⟨0,0,60,40,40,0⟩ ∧
    final .proportional course=some ⟨0,0,60,40,40,40⟩ ∧
    final .whole [payment]=some ⟨0,100,0,0,40,0⟩ ∧
    final .afterFull [payment]=some ⟨100,0,0,0,40,0⟩ ∧
    final .afterFull [payment,fund 10 2 60]=some ⟨0,100,0,0,100,0⟩ ∧
    view (file 7 7) .proportional [fund 10 1 3] 10 1=some ⟨4,3,0,0,3,0⟩ ∧
    view (file 7 7) .whole [fund 10 1 3] 10 1=some ⟨0,7,0,0,3,0⟩ := by
  repeat' first | apply And.intro | rfl

def inspect (f es) := view f .proportional es 16 9
theorem anotherOrigin :
    inspect x [payment]=some ⟨60,40,0,0,40,0⟩ ∧
    inspect {x with original:={x.original with b:={x.original.b with source:=88}}}
      [payment]=none := by
  exact ⟨rfl,rfl⟩
def alter (p : Person) := {payment with what:={payment.what with recipient:=p}}
def another := {x with original:={x.original with b:={x.original.b with creditor:=9}}}
theorem address :
    inspect x [payment,payment]=none ∧ inspect x [payment,pay 10 1 2 40]=none ∧
    inspect x [alter 3]=some ⟨100,0,0,0,0,40⟩ ∧
    inspect x [{payment with deal:=52}]=some ⟨100,0,0,0,0,40⟩ ∧
    inspect x [{payment with what:={payment.what with giver:=3}}]=some ⟨100,0,0,0,0,40⟩ ∧
    inspect another [payment]=none ∧ inspect {x with existsClaim:=false} [payment]=none ∧
    inspect {x with unit:=33} [payment]=none ∧
    inspect {x with sameLoss:=false} [payment]=none ∧
    inspect {x with wrongful:=false} [payment]=some ⟨100,0,0,0,40,0⟩ ∧
    inspect x [fund 6 1 40]=some ⟨100,0,0,0,0,40⟩ ∧
    inspect x [pay 10 1 1 40,fund 10 2 40]=some ⟨60,40,0,0,40,40⟩ ∧
    inspect x [payment,pay 10 2 1 40]=some ⟨60,0,0,40,40,0⟩ ∧
    inspect x [pay 9 1 2 80,payment]=some ⟨0,20,80,0,20,20⟩ ∧
    inspect x [payment,pay 11 1 2 80]=some ⟨0,40,60,0,40,20⟩ := by
  repeat' first | apply And.intro | rfl
def one := [payment,pay 10 2 2 60]
def two := [pay 10 1 2 60,fund 10 2 40]
def again := pay 10 3 2 40

theorem bothOrders :
    inspect {x with sameLoss:=false} [pay 10 1 2 100,fund 10 2 40] = none ∧
    inspect {x with sameLoss:=false} [payment,pay 10 2 2 100] = none ∧
    final .proportional one = some ⟨0,40,60,0,40,0⟩ ∧
    final .proportional two = some ⟨0,40,60,0,40,0⟩ ∧
    final .afterFull one = some ⟨40,0,60,0,40,0⟩ ∧
    final .afterFull two = some ⟨40,0,60,0,40,0⟩ ∧
    (final .afterFull one).map (payableToVictim x) = some 0 ∧
    final .afterFull (one++[again]) = some ⟨40,0,60,0,40,40⟩ ∧
    final .afterFull (two++[again]) = some ⟨40,0,60,0,40,40⟩ ∧
    final .lastProvider one = some ⟨40,0,60,0,40,0⟩ ∧
    final .lastProvider two = some ⟨0,40,60,0,40,0⟩ ∧
    final .whole one = some ⟨0,100,0,0,40,60⟩ ∧
    final .whole two = some ⟨0,40,60,0,40,0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Title.Trials
