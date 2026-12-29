import Dogma.RevivalTrials
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Dogma.Edict.Revival.Cargo
open Export

def file (wrong barred up : Bool) : File :=
  ⟨⟨order,⟨40,.invalidity,day 15,up⟩,day 10,day 15⟩,goods,day 9,[route],motive wrong,
     if barred then .bar else .original,false,[]⟩

def flag : Status → Nat
  | .remains => 1 | .restored => 2 | .excepted => 3 | .retained => 4 | .ceased => 5 | _ => 0

def manifest (d : Nat) (w x u : Bool) :=
  (what d (fun t => result .each (Tests.rule .removal) (file w x u) t (day 30)) 1).map
    (fun z => [flag z.1,z.2.1,z.2.2])

def trial (d : Nat) (w : Bool) (x : Evidence) (u : Bool) :=
  (x.options.filterMap (fun e => manifest d w e u)).eraseDups

theorem prior (w x u) :
    manifest 14 w x u=some (if w then [4,5,1] else [5,1,1]) ∧
    manifest 15 w x u=some (if u then
      (if w then [1,5,5] else if x then [3,1,1] else [2,5,5]) else
      if w then [4,5,1] else [5,1,1]) := by
  cases w <;> cases x <;> cases u <;> exact ⟨rfl,rfl⟩

theorem unknown :
    trial 15 true .unknown true=[[1,5,5]] ∧
    trial 15 false .unknown true=[[2,5,5],[3,1,1]] ∧
    trial 15 false .conflict true=[] ∧
    trial 14 false .unknown true=[[5,1,1]] ∧
    manifest 17 false false true=some [2,3,3] ∧ manifest 17 true true true=some [1,3,3] ∧
    manifest 17 false true true=none ∧ manifest 17 true false false=none := by
  repeat' first | apply And.intro | rfl

def received := {Tests.refuse (day 16) with received:=⟨16,1⟩,known:=⟨16,1⟩}
def dated := {file false false true with refusals:=[received]}

theorem retrospective :
    result .each (Tests.rule .removal) dated (day 15) (day 30)=.restored ∧
    result .each (Tests.option .removal) dated (day 15) (day 30)=.refused ∧
    result .each (Tests.option .removal) dated (day 15) (day 15)=.restored := by
  exact ⟨rfl,rfl,rfl⟩
end Dogma.Edict.Revival.Cargo
