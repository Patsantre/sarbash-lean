import Dogma.PledgeDifference
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Endorsement.Trial
open Collateral.Trial

def file (p : Nat) := {matter 2 2 p with cut:=⟨3,1⟩}
def act (q : Nat) := {Papers.send .endorsement q with key:=9}
def sheet (p : Nat) (a : Option Papers.Act) (x : Option Nat := none) :=
  (review (file p) (collateral 1 x) .allClaims 2 a).map fun y => (y.1.interest.fresh,y.2)
def old (p : Nat) (q : Papers.What) (d : Papers.Act) :=
  let b := file p
  Papers.deliver b.reading .forDebtor b.payment b.claim b.paid b.clauses b.cut q d

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem half :
    sheet 2 none=[(1,.amount 0 1)] ∧
    sheet 2 (some (act 1))=[(1,.amount 1 0)] ∧
    sheet 2 (some (act 2))=[(1,.discrepancy)] ∧
    old 2 .endorsement (act 1)=some (2,1) ∧
    old 2 .underlying (Papers.send .underlying 1)=some (2,1) ∧
    old 2 .underlying (Papers.send .underlying 2)=some (2,0) ∧
    sheet 1 (some (act 1)) (some 0)=[(0,.discrepancy)] ∧
    sheet 1 (some (act 1)) (some 1)=[(1,.amount 1 0)] ∧
    old 1 .endorsement (act 1)=some (1,0) := by
  repeat' first | apply And.intro | rfl

theorem openChoice :
    sheet 1 (some (act 1))=[(1,.amount 1 0),(0,.discrepancy)] ∧
    sheet 1 none=[(1,.amount 0 1),(0,.amount 0 0)] := by
  repeat' first | apply And.intro | rfl

theorem conditions :
    sheet 2 (some {act 1 with key:=10})=[(1,.amount 0 1)] ∧
    sheet 2 (some {act 1 with category:=.receipt})=[(1,.amount 0 1)] ∧
    sheet 2 (some {act 1 with byParty:=0})=[(1,.amount 0 1)] ∧
    sheet 2 (some {act 1 with toParty:=1})=[(1,.amount 0 1)] ∧
    sheet 2 (some {act 1 with when:=⟨2,0⟩})=[(1,.amount 0 1)] ∧
    sheet 2 (some {act 1 with when:=⟨2,1⟩})=[(1,.amount 0 1)] ∧
    sheet 2 (some {act 1 with when:=⟨2,2⟩})=[(1,.amount 1 0)] ∧
    sheet 2 (some {act 1 with when:=⟨3,2⟩})=[(1,.amount 0 1)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Collateral.Endorsement.Trial
