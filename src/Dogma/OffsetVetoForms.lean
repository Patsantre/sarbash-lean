import Dogma.OffsetSides
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

namespace Dogma.Offset.Veto.Case258
open Hearing.Examples Register
def issue (l c : Evidence) : Issue := {law:=l,contract:=c}
def notice : Hearing.File :=
  let f := record 70000 120000 70000
  let advance := {money 10 70000 true 14 with b:={(money 10 70000 true 14).b with deal:=18}}
  {f with d:={f.d with active:=advance,passive:=money 20 120000 false 10,notice:=⟨43,17,atDay 17,⟨1,2,10,20,70000,none⟩⟩}}
def file (x : Bool × Bool) : Registry :=
  let f := qualify .either (issue .unknown .unknown) notice x
  {rights:=fun k => if k=10 then some f.d.active else if k=20 then some f.d.passive else none,
   born:=fun _ => some (atDay 0),acts:=fun k => if k=43 then some f else none,
   copies:=fun k => if k=51 ∨ k=52 then some ⟨43,f.d.notice.what⟩ else none}
def deposit : Event := ⟨70,17,atDay 16,.payment ⟨20,1,2,.money 9,30000⟩⟩
def events := [deposit,Tests.receipt 71 51 18 1,Tests.receipt 72 52 18 2]
def actual (x : Bool × Bool) (es := events) (cut := Moment.mk 18 24) := do
  let r := file x
  let z ← report r {} es cut
  let a ← left r z 10
  let b ← left r z 20
  return (a,b,z.offset 10)
def predicted (l c : Bool) : Nat × Nat × Nat :=
  if l || c then (70000,90000,0) else (0,20000,70000)

theorem exact (l c : Bool) :
    actual (l,c)=some (predicted l c) := by cases l <;> cases c <;> rfl

def all (l c : Evidence) := (worlds (issue l c)).map fun x => actual x
theorem all_iff (l c : Evidence) (out : Option (Nat × Nat × Nat)) :
    out ∈ all l c ↔ ∃ a b, l.allows a=true ∧ c.allows b=true ∧ some (predicted a b)=out := by
  rw [all,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,w,e⟩
    exact ⟨a,b,((worlds_iff ..).mp w).1,((worlds_iff ..).mp w).2,(exact ..).symm.trans e⟩
  · rintro ⟨a,b,h,k,e⟩
    exact ⟨(a,b),(worlds_iff ..).mpr ⟨h,k⟩,(exact ..).trans e⟩
def laterPayments := events ++ [⟨73,18,atDay 19,.payment ⟨10,2,1,.money 9,70000⟩⟩,
  ⟨74,17,atDay 20,.payment ⟨20,1,2,.money 9,70000⟩⟩]
theorem paths :
    actual (false,false) events (atDay 18)=some (70000,90000,0) ∧
    actual (false,false) events ⟨18,1⟩=some (0,20000,70000) ∧
    actual (true,false) laterPayments (atDay 20)=some (0,20000,0) ∧
    actual (false,false) laterPayments (atDay 20)=none ∧
    (all .unknown .unknown).length=4 ∧ all .no .conflict=[] ∧
    all .yes .unknown=[some (70000,90000,0),some (70000,90000,0)] := by
  repeat' first | apply And.intro | rfl

def flag : Nat → Evidence | 0 => .no | 1 => .yes | 2 => .unknown | _ => .conflict
def rows (l c : Nat) :=
  let i := issue (flag l) (flag c)
  let k := barredBy .either i notice.d.notice.what
  let status := if k == .unknown then 2 else if k == .yes then 0 else 1
  (worlds i).map fun w =>
    match actual w with
    | some (a,b,n) => [status,a,b,n,w.1.toNat,w.2.toNat]
    | _ => []
theorem masks :
    rows 2 2=[[2,0,20000,70000,0,0],[2,70000,90000,0,0,1],[2,70000,90000,0,1,0],
      [2,70000,90000,0,1,1]] ∧
    rows 0 0=[[1,0,20000,70000,0,0]] ∧ rows 1 2=[[0,70000,90000,0,1,0],[0,70000,90000,0,1,1]] := by
  exact ⟨rfl,rfl,rfl⟩

end Dogma.Offset.Veto.Case258
