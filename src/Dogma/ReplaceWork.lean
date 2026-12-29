import Dogma.ReplaceValue
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
namespace Dogma.Injury.Replace.Work
open Whole.Tests
open Obligations.Damages (workDelay Ref)
open Obligations.Damages.Cover (Ending workLot)
open Redress.Fault.Trials (day)

def file : C :=
  let c := paid 100
  {c with performance:=c.performance ++
    [⟨"работы","середина",t 12,.external ⟨fresh,k,"секция",2,.principal⟩⟩]}
def stamp : Moment := ⟨24,12⟩
def agreed : Moment := day 25
def event : Ref String String := ⟨ref.contract,"работы","срыв",fresh,k,⟨21,0⟩⟩
def ending : Ending String String := ⟨event,t 24,t 24,.decided true (t 24)⟩
def contract (n p : Nat) : Contract :=
  let debt := {Injury.Work.wAfter with units:=n}
  let venue := Venue.setAddress {Venue.misc with claim:=debt} 35
  ⟨debt,venue,stamp,stamp,true,some (day 21),.yes,9,p⟩

def bargain (q x : Nat) : NewDeal := ⟨1,11,18,22,17,.work 10,.work 10,agreed,agreed,.yes,.yes,9,q,x⟩
def quote (y : Nat) : Spot := ⟨35,⟨17,22,.work 10⟩,.work 10,9,stamp,agreed,true,y⟩
def plan (p : Pool) (b : Bool) : Request :=
  ⟨.quotation,.subsequent,.full,if b then .rest else .deals,p⟩

def report (c : C) (cut q x y : Nat) (b : Bool) (pool : Pool) : Option (Nat × Report) := do
  let u : Obligations.Surety.Moment := ⟨cut,18⟩
  let s := t 30
  let state ← (c.statement u s).toOption
  let openWork ← state.duties.find? (fun m => m.id=="работы")
  if cut<24 then return (openWork.remaining,⟨0,0,0,0,none⟩)
  let some breach ← (workDelay c "работы" "срыв" (t 24) s fun _ => .liable).toOption | none
  if breach.ref != event then none else
    let lot ← (workLot c breach ending ⟨ref.contract,"работы","цена",10,1000,0⟩ "Тула" id s).toOption
    if lot.units != openWork.remaining || lot.currency != "рубль" || lot.item != "секция" then none else
      let terms := contract lot.units lot.price
      let next := if 0<q && 25≤cut then Access.agreed (bargain q x) else .absent
      let [z] := run (plan pool b) terms ⟨cut,18⟩ ⟨30,12⟩ next [quote y] none | none
      return (0,z)

def row (d q x y b : Nat) :=
  (report file d q x y (b==1) .group).map fun p =>
    [p.1,p.2.additional,(decide (0<p.2.additional)).toNat]

def both (z : Report) (add : List Value.Line) (s : Moment) :=
  Value.cost (⟨1,day 25,true,.spent,z.additional⟩::add) s
def extra (code cost existsN : Nat) : Option (List Nat) := do
  let z ← report file 26 2 cost 1400 false .group
  let ys := if existsN==1 then [Value.Line.mk code (day 25) true .spent 600] else []
  match both z.2 ys (day 30) with
  | none => return [1,0,0]
  | some n => return [0,n,(decide (n>0)).toNat]

def final (time : Obligations.Surety.Moment) : C := {file with performance:=file.performance ++
  [Obligations.ClaimTransfer.Entry.mk "работы" "сдано ещё" time (Obligations.DebtAssumption.Posting.external (Key:=String) ⟨fresh,k,"секция",2,.principal⟩)]}
theorem coverage :
    row 23 2 1300 1400 1=some [4,0,0] ∧
    row 24 2 1300 1400 1=some [0,1600,1] ∧
    row 26 2 1300 1400 1=some [0,1400,1] ∧
    row 26 2 1300 1400 0=some [0,600,1] ∧
    row 26 4 1300 1400 1=some [0,1200,1] ∧
    row 26 5 1300 1400 1=none ∧
    row 26 2 600 1400 1=some [0,0,0] ∧
    (report file 26 2 600 1400 true .independent).map (fun p => p.2.additional)=some 800 ∧
    report (final ⟨24,12⟩) 26 2 1300 1400 true .group=none ∧
    report (final ⟨24,13⟩) 26 2 1300 1400 true .group=none ∧
    (report (final ⟨24,11⟩) 26 2 1300 1400 true .group).map (fun p => p.2.additional)=some 600 ∧
    extra 1 1300 1=some [1,0,0] ∧ extra 2 1300 1=some [0,1200,1] ∧
    extra 1 1300 0=some [0,600,1] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Replace.Work
