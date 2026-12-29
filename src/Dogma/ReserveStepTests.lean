import Dogma.ReserveHistory
set_option autoImplicit false
namespace Dogma.Reserve.Steps.Example
open Reserve.Tests (pact payment table)
def conditions : Policy
  | 8 => some table
  | 9 => some {table with event:=9,direction:=.replenish,amount:=3}
  | 10 => some {table with event:=10,amount:=7}
  | _ => none
def act (i : Nat) (what : Action) : Entry := ⟨i,1,⟨3,i⟩,what⟩
def give : Credit := ⟨3,2,4,.money 1,true⟩
def pay : Credit := ⟨2,3,3,.money 1,true⟩
def release := act 1 (.event 8)
def wire := act 2 (.money 8 give)
def augment := act 3 (.event 9)
def extra := act 4 (.money 9 pay)
def drop := act 5 (.event 10)
def flow := [release,wire,augment,extra]
def run (xs : History) (i : Nat) :=
  (evaluate pact payment conditions xs ⟨3,i⟩).map fun z =>
    (z.cash,z.payable,z.expected,z.freed,z.added)

theorem sequence :
    run flow 0=some (10,0,0,0,0) ∧
    run flow 1=some (10,4,0,0,0) ∧
    run flow 2=some (6,0,0,4,0) ∧
    run flow 3=some (6,0,3,4,0) ∧
    run flow 4=some (9,0,0,4,3) ∧
    run (flow++[drop]) 5=some (9,7,0,4,3) ∧
    run [release,drop] 5=none ∧ run [release,wire,drop] 5=none ∧
    run [release,wire,augment,drop] 5=none ∧
    run [release,augment] 5=some (10,4,3,0,0) := by
  repeat' first | apply And.intro | rfl

theorem oneTime :
    run [wire] 5=none ∧
    run [release,act 2 (.event 8)] 5=none ∧
    run [release,wire,act 3 (.money 8 give)] 5=none ∧
    run [release,{wire with uid:=1}] 5=none ∧
    run [release,{wire with deal:=2}] 5=none ∧
    run [release,act 2 (.money 8 {give with sender:=1})] 5=none ∧
    run [release,act 2 (.money 8 {give with asset:=.money 2})] 5=none ∧
    run [release,act 2 (.money 8 {give with units:=3})] 5=none ∧
    run [release,act 2 (.money 9 give)] 5=none ∧
    run [release,act 2 (.money 8 {give with received:=false})] 5=none ∧
    run [release,wire,{augment with deal:=2},extra] 5=none ∧
    run [release,wire,augment,extra] 5=some (9,0,0,4,3) := by
  repeat' first | apply And.intro | rfl
end Dogma.Reserve.Steps.Example
