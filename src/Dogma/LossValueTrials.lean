import Dogma.LossValue
set_option autoImplicit false
namespace Dogma.Injury.Value.Trials
open Redress
open Redress.Fault.Trials (day)
open Obligations.Damages (Trading)

def l : Line := ⟨7,day 5,true,.damage,60⟩
def t : Trading := ⟨100,70,0,0⟩
def outlet (n x y r : Nat) : List Nat :=
  match decideLoss l 8 (day 6) .floor t true n x y r with
  | none => [0,0,0,0,2]
  | some z => [z.actual,z.expected,z.restored,z.owing,(decide (z.owing>0)).toNat]

def cash (n : Nat) : Line := {l with kind:=.spent,estimate:=n}
def later : Line := {l with kind:=.needed true,estimate:=8}
def cap (c : Cap.Clause) : Option Nat := do
  let n ← cost [later] (day 11)
  let f := Cap.Entry.mk Chattel.Trials.breach 1 2 n 0 false false
  return Cap.due .author f none {c with cap:=6} (day 11)
def rent (d : Nat) : Income := ⟨81,day d,day 12,true,4⟩
def hire (v ok d) := (gain 81 (day 8) (day 10) (day 12) (rent d)).map (profit v t ok)
theorem equipment :
    hire .floor false 8=some 4 ∧ hire .substitute false 8=some 4 ∧
    hire .feasible false 8=some 0 ∧ hire .feasible true 8=some 30 ∧
    hire .substitute true 8=some 4 ∧ hire .floor false 7=some 0 ∧
    hire .floor false 10=some 0 ∧
    gain 80 (day 8) (day 10) (day 12) (rent 9)=some 0 ∧
    gain 81 (day 8) (day 10) (day 11) (rent 9)=none := by decide

theorem matters :
    cost [later] (day 4)=none ∧ cost [later] (day 5)=some 8 ∧
    cost [{later with kind:=.needed false}] (day 5)=some 0 ∧
    cost [{later with kind:=.destroyed}] (day 5)=some 8 ∧
    cost [cash 8] (day 5)=some 8 ∧ cost [later,cash 8] (day 5)=none ∧
    cost [l,cash 8] (day 5)=none ∧ cost [l,{cash 8 with loss:=12}] (day 5)=some 68 ∧
    cap (Resale.clause false)=some 6 ∧ cap (Resale.clause true)=some 8 ∧
    cap {Resale.clause false with otherBar:=true}=some 8 ∧
    outlet 40 20 15 7=[60,40,20,65,1] ∧ outlet 40 70 15 7=[60,40,60,25,1] ∧
    outlet 40 70 80 7=[60,40,60,0,0] ∧ outlet 40 20 15 8=[0,0,0,0,2] := by decide

theorem reconstructed (n x y : Nat) :
    outlet n x y 7=
      [60,max 30 n,min 60 x,60+max 30 n-(min 60 x+y),
        (decide (60+max 30 n>min 60 x+y)).toNat] := by
  change [60,max 30 n,min 60 x,60-x+max 30 n-y,
    (decide (60-x+max 30 n-y>0)).toNat]=_
  rw [show 60-x+max 30 n-y=60+max 30 n-(min 60 x+y) by omega]
  by_cases h : 60+max 30 n>min 60 x+y
  · simp [h,show 60+max 30 n-(min 60 x+y)>0 by omega]
  simp [h,show 60+max 30 n-(min 60 x+y)=0 by omega]
end Dogma.Injury.Value.Trials
