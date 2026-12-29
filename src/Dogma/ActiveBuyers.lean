import Dogma.ActiveSingle
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Plural.Active.Single.Buyers
open Trials




structure Purchase where
  coBuyer : Bool := true
  sharedTitle : Bool := true
  indivisible : Bool := false
  clause : Bool := false

def implied (v : Title) (x : Purchase) :=
  v==Title.commonProperty && x.coBuyer && x.sharedTitle

def sale (v : Title) (x : Purchase) : FileAt :=
  let g := {tractor.group with holders:=⟨20,if x.coBuyer then [21] else []⟩}
  let f := {tractor with object:=.thing 9,face:=1,group:=g}
  {base with debt:={file:=f,holders:={agreed:=x.clause || implied v x,indivisible:=x.indivisible}}}

theorem basis (v x) : active (sale v x).debt=true ↔
    x.coBuyer=true ∧ (x.indivisible=true ∨ x.clause=true ∨
      v=.commonProperty ∧ x.sharedTitle=true) := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> cases v <;> decide

def rightTo (v : Title) (x : Purchase) (p : Person) :=
  available .fixed .all (sale v x) ⟨[],[]⟩ (day 5) p

def delivered (p q r : Person) (kind := 9) :=
  let a := sale .rule {indivisible:=true}
  Balance.check .fixed .all a
    ⟨[signed a p 1 ⟨5,1⟩],[wire 2 q 1 5 2 10 (.thing kind)]⟩ (day 5) r

theorem spouses :
    rightTo .rule {indivisible:=true} 20=some 1 ∧
    rightTo .rule {indivisible:=true} 21=some 1 ∧
    rightTo .rule {clause:=true} 21=some 1 ∧
    rightTo .rule {} 21=none ∧
    rightTo .commonProperty {} 21=some 1 ∧
    rightTo .commonProperty {sharedTitle:=false} 21=none ∧
    rightTo .commonProperty {coBuyer:=false,indivisible:=true} 21=none ∧
    rightTo .rule {indivisible:=true} 22=none ∧
    delivered 20 20 21=some .closed ∧ delivered 21 21 20=some .closed ∧
    delivered 20 20 20=some .closed ∧ delivered 20 20 21 8=none ∧
    delivered 20 21 21=some (.ready 1 false (.only 20)) ∧
    delivered 20 20 22=none := by
  repeat' first | apply And.intro | rfl

def remaining (n p : Nat) (a := base) :=
  available .fixed .first a ⟨[ask20 4],[wire 3 21 n 10 2]⟩ (day 10) p

theorem balance :
    remaining 40 20=some 60 ∧ remaining 40 21=some 60 ∧
    remaining 40 22=none ∧ remaining 40 20 (delay [20])=none ∧
    remaining 40 21 (delay [20])=some 60 ∧
    remaining 100 20=none ∧ remaining 100 21=none ∧
    remaining 40 21 (delay [20,21])=none ∧
    available .fixed .all base ⟨[],[]⟩ (day 5) 20=some 100 ∧
    available .fixed .all base ⟨[],[]⟩ (day 5) 21=some 100 ∧
    available .fixed .all base ⟨[],[]⟩ (day 4) 21=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Active.Single.Buyers
