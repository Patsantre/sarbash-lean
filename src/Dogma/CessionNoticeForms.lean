import Dogma.CessionMaterials
import Dogma.CrossBook
set_option autoImplicit false
namespace Dogma.Cession.Mail.Trials
open Cession.Trials Mail.Archive

theorem tie :
    oldRun [y,x,latest 2] = some (8,8,100,[]) ∧ actual [y,x,latest 2] = none ∧
    once [letter m 3 9 2] = some (6,6,100,[]) ∧ firstPaid [letter m 3 9 2] = none := by
  repeat' first | apply And.intro | rfl

def a1 : Move := ⟨11,17,7,4,1,2,⟨6,9⟩⟩
def a2 : Move := ⟨12,17,7,4,2,3,⟨7,0⟩⟩
def note (a : Move) (k day : Nat) := {letter a k day 0 with addressed:=a.debtor}
def firstTwo (day initial finalDay : Nat) :=
  let b := inbox [note a1 1 initial,note a2 2 finalDay]
  let t : Moment := ⟨day,0⟩
  let r := {bare with b:={bare.b with units:=10000,creditor:=1,debtor:=4}}
  let acts := [changeOf a1 10000,changeOf a2 10000]
  (review r b t acts).map fun s =>
    [target b t s.first s.history,(! (gaps b t s.history).isEmpty).toNat,s.current.b.creditor,s.current.b.units]

def stages (day arrived old proof : Nat) :=
  let more := if arrived=1 then [note a2 (if old=1 then 2 else 3) 9] else []
  let ps := if proof=1 then [Paper.mk a2 4 2 .confirmation true ⟨10,0⟩] else []
  let b := inbox (note a1 1 8::more) .writing ps
  let t : Moment := ⟨day,0⟩
  let dest := target b t 1 [a1,a2]
  let missing := !(gaps b t [a1,a2]).isEmpty
  [dest,missing.toNat,(missing && (Moment.mk 11 0).through t).toNat,dest-1]

def price : Move := ⟨11,17,7,2,20,30,⟨5,0⟩⟩

def bar (who ground message : Nat) :=
  let xs := if message=1 then [note price who 10] else []
  let first := seen (inbox xs) ⟨20,0⟩ price
  !first || (Moment.mk ground 0).earlier ⟨10,0⟩

def afterOffset (who ground message : Nat) :=
  let a : Offset.Bal := ⟨60,50,10,0⟩
  let z := (Offset.close a (if bar who ground message then 40 else 0)).getD a
  let used := (0 < z.net : Bool).toNat
  [1,60,z.net,30,z.left,z.counter,30+z.left,used,2*used]

theorem raw :
    firstTwo 10 11 8 = some [3,1,3,10000] ∧ firstTwo 7 11 8 = some [1,0,3,10000] ∧
    firstTwo 10 8 10 = some [3,0,3,10000] ∧
    stages 11 1 0 0 = [3,1,1,2] ∧ stages 11 1 1 0 = [3,0,0,2] ∧
    stages 9 1 0 1 = [3,1,0,2] ∧ stages 10 1 0 1 = [3,0,0,2] ∧
    afterOffset 20 10 1 = [1,60,0,30,60,50,90,0,0] ∧
    afterOffset 40 10 1 = [1,60,40,30,20,10,50,1,2] := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.Trials
