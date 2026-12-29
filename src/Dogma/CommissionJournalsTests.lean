import Dogma.CommissionJournals
set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 12000000
namespace Dogma.ByLaw.Failure.Example
open Assumption.Defence (Time)
def yes : Fact := .decided true ⟨5,1⟩
def no : Fact := .decided false ⟨5,1⟩
def later : Time := ⟨6,1⟩
def now : Time := ⟨4,2⟩
def old : Time := ⟨4,1⟩
def cash (n:=25) (who:=6) (d:=3) (k:=1) : Paid :=
  ⟨k,57,⟨d,1⟩,.pay ⟨8,who,.money 1,n,false⟩⟩
def supply (n:=4) (who:=6) (d:=3) (k:=2) : Sent :=
  ⟨k,58,⟨d,2⟩,.external ⟨who,8,.work 8,n,.principal⟩⟩
def x : File :=
  ⟨44,17,6,7,Tests.price,{Tests.work with units:=10},now,yes,yes,yes,
    ⟨1,1⟩,⟨10,1⟩,[cash],[supply],false⟩
def value (y : File) (t:=now) (s:=later) := inspect y t s
def beforeBoth (a:=75) (b:=6) : Option (Result × Bool) := some (⟨6,a,6,b,none⟩,true)
def afterBoth (a:=75) (b:=6) : Option (Result × Bool) := some (⟨7,a,7,b,some now⟩,true)
theorem states :
    value x old=beforeBoth ∧
    value x=afterBoth ∧
    value x now ⟨5,0⟩=none ∧ value x now ⟨5,1⟩=afterBoth ∧
    value {x with declared:=no}=beforeBoth ∧
    value {x with intended:=no}=beforeBoth ∧
    value {x with instruction:=no}=beforeBoth ∧
    value {x with instruction:=.pending}=none ∧
    value {x with intended:=no,instruction:=.pending}=beforeBoth ∧
    value {x with declared:=.decided true old}=none ∧
    value {x with duty:={x.duty with source:=9}}=none ∧
    value {x with duty:={x.duty with creditor:=11}}=none ∧
    value {x with duty:={x.duty with basis:=.injury}}=none := by
  repeat' first | apply And.intro | rfl

theorem accounts :
    value {x with money:=[],deliveries:=[]}=afterBoth 100 10 ∧
    value {x with money:=[cash,cash],deliveries:=[supply,supply]}=afterBoth ∧
    value {x with money:=[cash,cash 26]}=none ∧
    value {x with money:=[cash 25 6 3 11]}=afterBoth 100 6 ∧
    value {x with deliveries:=[supply 4 6 3 22]}=afterBoth 75 10 ∧
    value {x with deliveries:=[supply 4 7 3]}=none ∧
    value {x with deliveries:=[supply 4 7 5]} later=afterBoth ∧
    value {x with money:=[cash 100]}=none ∧
    value {x with deliveries:=[supply 10]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.ByLaw.Failure.Example
