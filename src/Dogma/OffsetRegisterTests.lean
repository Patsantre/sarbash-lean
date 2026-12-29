import Dogma.OffsetBudget
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
namespace Dogma.Offset.Register.Tests
open Hearing.Examples
def effective (key right debt : Key) (q := 3) : Hearing.File :=
  let f := record 5 8 q
  let x := money right 5 true 2
  let y := money debt 8 false 1
  {f with d:=⟨y,x,⟨key,17,atDay 1,⟨1,2,right,debt,q,none⟩⟩,none⟩}
def application : Key → Option Hearing.File
  | 31 => some (effective 31 10 20)
  | 32 => some (effective 32 10 20)
  | 33 => some (effective 33 10 21)
  | 34 => some (effective 34 11 21)
  | 35 => some (effective 35 10 20 5)
  | _ => none

def documents (key : Key) : Option Copy := do
  let id := if key=130 ∨ key=131 ∨ key=136 then 31 else key-100
  let f ← application id
  return ⟨id,if key=130 then {f.d.notice.what with amount:=4} else f.d.notice.what⟩

def source : Registry :=
  {rights:=fun i => if i=10 ∨ i=11 then some (money i 5 true 2)
    else if i=20 ∨ i=21 then some (money i 8 false 1) else none,
   born:=fun _ => some (atDay 0),acts:=application,copies:=documents}

def receipt (id paper d pos : Nat) (who := 2) : Event :=
  ⟨id,17,⟨d,pos⟩,.delivery paper who⟩
def payment (key n : Nat) : Event :=
  ⟨41,17,⟨2,1⟩,.payment ⟨key,2,1,.money 9,n⟩⟩
def read (xs : List Event) (t := Moment.mk 4 0) (r := source) (v : Policy := {}) :=
  (report r v xs t).map fun z => (z.offset 10,z.offset 11,z.offset 20,z.offset 21,z.money 10)
def x := receipt 41 131 2 1
def again := receipt 42 131 3 1
def q := receipt 42 132 3 1
def defect := receipt 42 130 3 1

theorem copies :
    read [x,again]=some (3,0,3,0,0) ∧ read [x,receipt 42 136 3 1]=some (3,0,3,0,0) ∧ read [x,q]=some (5,0,5,0,0) ∧
    read [x,defect]=none ∧ read [x,x]=none ∧ read [again,x]=none ∧
    read [receipt 41 131 2 1 1,again]=some (3,0,3,0,0) ∧
    read [receipt 41 131 2 1 1]=some (0,0,0,0,0) ∧
    read [x,defect] (atDay 3)=some (3,0,3,0,0) ∧
    read [x,q] (atDay 4) source {volume:=.exact}=some (3,0,3,0,0) ∧
    read [x,q] (atDay 4) source {volume:=.entire}=some (5,0,5,0,0) := by
  repeat' first | apply And.intro | rfl

def unknown : Registry :=
  {source with rights:=fun i => if i=10 then none else source.rights i}

theorem stock :
    read [payment 10 4,receipt 42 135 3 1]=some (1,0,1,0,4) ∧
    read [payment 10 5,receipt 42 135 3 1]=some (0,0,0,0,5) ∧
    read [payment 10 4,receipt 42 135 3 1] (atDay 4) unknown=none ∧
    read [payment 10 4,receipt 42 135 3 1] (atDay 4) source {volume:=.exact}=some (0,0,0,0,4) ∧
    read [payment 10 6]=none ∧ read [payment 20 4]=none ∧
    read [receipt 41 131 1 1,again]=some (0,0,0,0,0) ∧
    read [receipt 41 131 1 1,q]=some (3,0,3,0,0) ∧
    read [receipt 41 131 2 1,receipt 42 133 2 1]=none := by
  repeat' first | apply And.intro | rfl

def plan (firstB separate : Bool) :=
  let y := receipt 42 (if separate then 134 else 133) 2 (if firstB then 2 else 1)
  if firstB then [x,y] else [y,receipt 41 131 2 2]
def output (firstB separate : Bool) (t : Moment) :=
  (report source {} (plan firstB separate) t).map fun z => (z.offset 20,z.offset 21)
def onePlan (separate : Bool) (xs : List Moment) :=
  [true,false].map fun b => xs.map (output b separate)
theorem histories (separate : Bool) (xs : List Moment) (ys : List (Option (Nat × Nat))) :
    ys ∈ onePlan separate xs ↔ ∃ b, xs.map (output b separate) = ys := by
  rw [onePlan,List.mem_map]
  exact ⟨fun ⟨b,_,g⟩ => ⟨b,g⟩,fun ⟨b,g⟩ => ⟨b,by cases b <;> decide,g⟩⟩

theorem alternatives :
    output true false (atDay 3)=some (3,2) ∧
    output false false (atDay 3)=some (2,3) ∧
    output true true (atDay 3)=some (3,3) ∧
    read (plan true true)=some (3,3,3,3,0) ∧
    read (plan true false)=some (5,0,3,2,0) ∧
    [some (3,2),some (2,3)] ∉ onePlan false [atDay 3,atDay 4] ∧
    [some (3,3)] ∉ onePlan false [atDay 3] ∧
    [some (2,3),some (2,3)] ∈ onePlan false [atDay 3,atDay 4] := by
  repeat' first | apply And.intro | rfl | decide
def dated (born : Option Moment) (one two : Moment) : Registry :=
  let debt := {money 10 5 true 2 with term:=.demand}
  {source with
    rights:=fun i => if i=10 then some debt else source.rights i
    born:=fun i => if i=10 then born else source.born i
    acts:=fun i => (application i).map fun f =>
      {f with d:={f.d with active:=debt},bornActive:=if i=31 then one else two}}

def across (first second : Nat) :=
  read [x,q] (atDay 4) (dated (some (atDay first)) (atDay first) (atDay second))

def moneyAt (born : Option Moment) :=
  read [payment 10 4] (atDay 4) (dated born (atDay 0) (atDay 0))

theorem birth :
    across 0 0=some (5,0,5,0,0) ∧ across 0 4=none ∧ across 4 0=none ∧
    across 4 4=some (0,0,0,0,0) ∧
    moneyAt (some ⟨2,0⟩)=some (0,0,0,0,4) ∧
    moneyAt (some ⟨2,1⟩)=some (0,0,0,0,4) ∧
    moneyAt (some ⟨2,2⟩)=none ∧ moneyAt (some ⟨4,0⟩)=none ∧ moneyAt none=none ∧
    read [x] (atDay 4) {source with born:=fun i => some (atDay (if i=20 then 1 else 0))}=none ∧
    read [payment 10 4] (atDay 4) {source with born:=fun _ => some ⟨2,1⟩}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Register.Tests
