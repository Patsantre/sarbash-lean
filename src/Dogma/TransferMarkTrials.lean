import Dogma.TransferPrescription
import Dogma.PledgeTrials
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Prescription.Trial
open Collateral Collateral.Trial

def file (p : Nat) := {matter 2 2 p with cut:=⟨4,1⟩}
def mark (k : Nat) (t : Moment := ⟨3,0⟩) : Mark := ⟨k,0,t,true⟩
def days (v : Construction) (u : Mark) (p := 2) (k := 8) :=
  (report v (file p) k 0 4 (some u)).map fun x => x.2.2.2.2.2.2

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem period :
    days .law (mark 7)=some 3 ∧
    days .substitute (mark 7)=some 2 ∧
    days .law (mark 8)=some 0 ∧
    days .substitute (mark 8)=some 3 ∧
    days .substitute (mark 8) 1=none ∧
    days .law (mark 7) 1=some 3 ∧
    days .substitute (mark 7) 2 7=none ∧
    days .law (mark 7 ⟨4,0⟩)=some 0 ∧
    days .substitute (mark 8 ⟨4,1⟩)=some 4 ∧
    days .substitute (mark 8 ⟨4,2⟩)=some 2 ∧
    days .law {mark 7 with effective:=false}=some 0 ∧
    days .substitute {mark 8 with author:=1}=some 2 := by
  repeat' first | apply And.intro | rfl

theorem early :
    let z := made (file 2).payment
    ¬Uses .substitute z 8 0 4 (file 2).cut (mark 8 ⟨2,0⟩) ∧
    Uses .substitute z 8 0 4 (file 2).cut (mark 8 ⟨2,1⟩) ∧
    Uses .law z 8 0 4 (file 2).cut (mark 7 ⟨2,0⟩) ∧
    term .substitute z 0 4 4 (some (entry (mark 7)))=3 ∧
    left .substitute z 8 0 4 (file 2).cut (some (mark 7))=2 := by
  decide
end Dogma.Personal.Transfer.Prescription.Trial
