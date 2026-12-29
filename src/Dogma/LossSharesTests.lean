import Dogma.LossSharesProof
import Dogma.LossPairTests

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
namespace Dogma.Injury.Restitution.Batch.Shares.Trials
open Batch.Tests (book debit idle hit pay five way)

def order : Sheet := ⟨episode (hit 42),episode (hit 43),five,43,.yes⟩
def pair (s : Sheet) (x y : Nat) :=
  read .explanation (debit 42) (idle 43) s x y
def bookPair (es : List Wire) (x y : Nat) :=
  read .explanation (book 42 [way 42] es) (book 43 [] es) order x y

theorem apportioned :
    inspect .explanation (debit 42) (idle 43)=some (⟨5,7,0⟩,⟨0,12,0⟩) ∧
    pair order 5 0=some (⟨5,7,0⟩,⟨0,12,0⟩) ∧
    pair order 2 3=some (⟨2,10,0⟩,⟨3,9,0⟩) ∧
    pair order 3 2=some (⟨3,9,0⟩,⟨2,10,0⟩) ∧
    pair order 0 5=some (⟨0,12,0⟩,⟨5,7,0⟩) ∧
    pair order 3 3=none ∧ pair order 2 2=none ∧ pair order 5 5=none := by
  repeat' first | apply And.intro | rfl

theorem six :
    variants .explanation (debit 42) (idle 43) order =
    [(0,5,some (⟨0,12,0⟩,⟨5,7,0⟩)),(1,4,some (⟨1,11,0⟩,⟨4,8,0⟩)),
     (2,3,some (⟨2,10,0⟩,⟨3,9,0⟩)),(3,2,some (⟨3,9,0⟩,⟨2,10,0⟩)),
     (4,1,some (⟨4,8,0⟩,⟨1,11,0⟩)),(5,0,some (⟨5,7,0⟩,⟨0,12,0⟩))] := by rfl

theorem binding :
    pair {order with proved:=.unknown} 2 3=none ∧
    pair {order with source:=episode (hit 43)} 2 3=none ∧
    pair {order with target:=episode (hit 44)} 2 3=none ∧
    pair {order with forRight:=42} 2 3=none ∧
    pair {order with paid:={five with uid:=2}} 2 3=none ∧
    pair {order with paid:={five with what:={five.what with recipient:=9}}} 2 3=none ∧
    bookPair [five,five] 2 3=none ∧
    bookPair [five,{pay 2 43 3 with uid:=1}] 2 3=none ∧
    bookPair [five,pay 2 42 11,pay 3 43 8] 2 3=some (⟨12,0,1⟩,⟨11,1,0⟩) ∧
    bookPair [five,pay 2 42 11,pay 3 43 8] 1 4=some (⟨12,0,0⟩,⟨12,0,0⟩) := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Restitution.Batch.Shares.Trials
