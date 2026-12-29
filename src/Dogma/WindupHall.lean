import Dogma.WindupTrials
set_option autoImplicit false
namespace Dogma.Windup.Hall
open Mortal.Hall (order two evidence)
open Mortal.Tests (day)

def form : Nat → Kind
  | 0 => .liquidation | 1 => .removal | 2 => .starting | _ => .reorganization

def query (s k g v x : Nat) :=
  let entry := Entry.mk 40 2 (day 12) (form k) (evidence v) (day 14) (evidence g)
  let q := Book.mk order entry [two]
  let n := (atClose q).openAmount
  match ordinary entry (day 12) (day s) (evidence x) with
  | .stays => [0,n,0]
  | .needFacts => [2,0,0]
  | .special => [3,0,0]
  | .invalid => []
  | .ended =>
    match writeOff q .debtor (day 12) (day s) (evidence x) with
    | some z => [1,n-z,z] | none => []

theorem interim (e : Entry) (c s : Moment) (g : c.through s=true)
    (k : e.kind=.starting ∨ e.kind=.reorganization) :
    status e c s=.stays := by
  rcases k with k|k <;> simp [status,g,finalEvent,k]

theorem shared (e : Entry) (c s) :
    status {e with kind:=.liquidation} c s=status {e with kind:=.removal,ordinary:=.yes} c s := by
  cases h : e.proof <;> simp [status,finalEvent,h]

theorem old :
    query 14 0 2 1 1=[1,0,8] ∧ query 14 1 1 1 1=[1,0,8] ∧
    query 13 0 2 1 1=[2,0,0] ∧ query 14 1 2 1 1=[2,0,0] ∧
    query 14 1 0 1 1=[3,0,0] ∧ query 14 0 1 1 0=[3,0,0] ∧
    query 13 2 2 1 0=[0,8,0] ∧ query 13 3 2 1 0=[0,8,0] ∧
    query 14 1 2 0 0=[0,8,0] ∧ query 11 1 0 1 0=[] ∧ query 14 0 1 3 1=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Hall
