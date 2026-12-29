import Dogma.BatchAfterExit
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Exchange.Batch.Trials
def silent (n : Nat) :=
  let s := sale n 1 .advance
  {s with supply:={s.supply with provisions:=[]}}
def one := sent (goods 2) 1 7 ⟨2,3⟩
def theLast := record 0 1 ++ [one]
def complete (o : Order) (xs : Entries) :=
  remainingClaim o xs cut (stand 1) 1

theorem lastOne :
    complete (silent 2) (record 0 1)=some (⟨0,1,1,0⟩,.pass) ∧
    ceased (silent 2) theLast cut (stand 1)=none ∧
    complete (silent 2) theLast=some (⟨1,0,1,0⟩,.amount) ∧
    complete {silent 2 with voluntaryPieces:=[7]} theLast=some (⟨1,0,1,0⟩,.amount) ∧
    complete (silent 3) theLast=none ∧
    complete {silent 3 with voluntaryPieces:=[7]} theLast=some (⟨1,1,1,0⟩,.insufficient) ∧
    complete {silent 3 with voluntaryPieces:=[1]} (record 1 2 ++ [one])=some (⟨2,0,1,0⟩,.amount) ∧
    complete (silent 3) (record 1 2 ++ [one])=none ∧
    complete (silent 2) (record 1 1)=none ∧
    complete (silent 2) (record 0 1 ++ [{one with time:=⟨2,0⟩}])=none ∧
    complete (silent 2) (record 0 1 ++ [{one with uid:=13}])=none ∧
    complete (silent 2) (record 0 1 ++ [sent (goods 2) 2 7 ⟨2,3⟩])=none ∧
    complete {silent 2 with daily:=[(2,0)]} theLast=none ∧
    remainingClaim (silent 2) theLast ⟨2,2⟩ (stand 1) 1=some (⟨0,1,1,0⟩,.pass) := by
  repeat' first | apply And.intro | rfl
end Dogma.Exchange.Batch.Trials
