import Dogma.PledgePieces
import Dogma.PledgeTrials
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace Dogma.Personal.Transfer.Collateral.Pieces.Tests
open Trial
def p (i n : Nat) : Part := ⟨i,⟨9,7,3⟩,n⟩
def split := [p 11 4,p 12 2]
def run (ps : List Part) (g:=collateral 10) (b:=ten) := Pieces.inspect b g ps

theorem several :
    run split=some [⟨4,0⟩,⟨1,1⟩] ∧
    run split.reverse=some [⟨2,0⟩,⟨3,1⟩] ∧
    run [p 11 6]=some [⟨5,1⟩] ∧
    run (split++[p 13 6])=some [⟨4,0⟩,⟨1,1⟩,⟨0,4⟩] ∧
    run [p 13 6,p 11 4,p 12 2]=some [⟨5,1⟩,⟨0,4⟩,⟨0,0⟩] ∧
    run [p 11 4,p 12 1]=some [⟨4,0⟩,⟨1,0⟩] := by
  repeat' first | apply And.intro | rfl

theorem sameTitles :
    run [p 11 4,p 11 2]=none ∧
    run [p 11 4,{p 12 2 with pledge:=⟨9,7,6⟩}]=none ∧
    run [p 11 4,{p 12 2 with pledge:=⟨9,8,3⟩}]=none ∧
    run [p 11 4,{p 12 2 with pledge:=⟨10,7,3⟩}]=none ∧
    run split (collateral 9)=none ∧
    run split (collateral 10) (Trial.altered .security .unknown)=none ∧
    run split (collateral 10) (Trial.altered .title .yes)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Collateral.Pieces.Tests
