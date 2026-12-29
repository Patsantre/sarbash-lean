import Dogma.CessionPresence
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
namespace Dogma.Cession.Prospect.Live.Tests
open Trials (first now bySale)

def agreed : Agreement := {now with agreed:=⟨7,2⟩}
def sale (born : Moment) := {first with born:=born}
def old := sale ⟨3,1⟩
def newSale := sale ⟨9,1⟩
def later := {agreed with waitUntil:=some ⟨10,2⟩}
def endDay : Moment := ⟨11,0⟩
def pay (d i n : Nat) : Item Delivery := ⟨18,17,⟨d,i⟩,⟨7,2,3,.money 1,n⟩⟩
def ask (a : Agreement) (x : Sale) (t : Moment) (ps : Payments) (complete := endDay) :=
  let z := assess a x t complete ps
  let u := pass a x t complete ps true
  (z.map (fun k => (k.openAmount,status k 80)),u.map fun r => (r.acquired.date,r.part.acquired.b.units))

def atSeven (ps : Payments) (complete := endDay) :=
  ask agreed old ⟨7,2⟩ ps complete

theorem existing :
    atSeven [pay 7 1 21]=(some (79,.short 1),some (⟨7,2⟩,79)) ∧
    atSeven [pay 7 1 20]=(some (80,.fits),some (⟨7,2⟩,80)) ∧
    atSeven [pay 7 3 21]=(some (100,.fits),some (⟨7,2⟩,100)) ∧
    atSeven [pay 7 1 100]=(some (0,.absent),none) ∧
    atSeven [pay 7 2 21]=(none,none) ∧
    atSeven [pay 7 1 21] ⟨7,1⟩=(none,none) ∧
    atSeven [pay 2 1 21]=(none,none) ∧
    atSeven [pay 7 1 21,pay 7 3 21]=(none,none) ∧
    atSeven [{pay 7 1 21 with what:=⟨7,4,3,.money 1,21⟩}]=(none,none) ∧
    atSeven [{pay 7 1 21 with what:=⟨7,2,6,.money 1,21⟩}]=(none,none) := by
  repeat' first | apply And.intro | rfl

def byTen (xs : List Sale) (complete := endDay) (t := endDay) :=
  (appeared agreed bySale xs ⟨10,2⟩ t complete).map (List.map Sale.born)

theorem future :
    byTen []=some [] ∧ byTen [sale ⟨10,3⟩]=some [] ∧
    byTen [sale ⟨10,2⟩]=some [⟨10,2⟩] ∧ byTen [newSale]=some [⟨9,1⟩] ∧
    byTen [newSale] ⟨10,1⟩=none ∧ byTen [] endDay ⟨10,1⟩=none ∧
    byTen [old,newSale]=none ∧
    ask later newSale ⟨10,2⟩ [pay 10 1 100]=(some (0,.absent),none) ∧
    ask agreed newSale ⟨9,1⟩ [pay 10 1 100]=(some (100,.fits),some (⟨9,1⟩,100)) ∧
    ask agreed newSale ⟨10,2⟩ [pay 10 1 100]=(none,none) ∧
    ask later newSale ⟨10,2⟩ [pay 10 1 40]=(some (60,.short 20),some (⟨10,2⟩,60)) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Prospect.Live.Tests
