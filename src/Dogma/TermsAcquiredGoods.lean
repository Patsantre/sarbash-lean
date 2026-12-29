import Dogma.TermsAcquiredDelivery
import Dogma.TermsAcquiredTests
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Cession.TermsAcquired.Quantity.Goods
open Tests

def lot (o : Object) (xs : List (Item Delivery)) : Case :=
  {estate with initial:={initial with b:={initial.b with object:=o,units:=1}},payments:=xs}
def send (n whom : Nat) (t : Moment) : Item Delivery :=
  ⟨31,17,t,⟨7,2,whom,.thing n,1⟩⟩
def showAt (f : Case) := snapshot f rows common none
def require (f : Case) (n : Nat := 13) (who : Nat := 6) (whereAt : Nat := 42) :=
  (exerciseNow f rows common none (site whereAt) due ⟨who,2,.doAct,.thing n,1⟩).map
    fun p => (p.1.current.b.units,p.2)

def empty := lot (.thing 13) []
def first (n c : Nat) := lot (.thing 13) [send n c ⟨5,0⟩]
def late := lot (.thing 13) [send 13 6 ⟨5,2⟩]

theorem restore :
    TermsAcquired.snapshot empty rows common none = none ∧
    showAt empty = some (.ordinary,3,6,2,move.date,1,⟨due,[⟨42,none⟩]⟩) ∧
    showAt empty = showAt (lot (.money 1) []) ∧
    require empty = some (1,true) ∧ require empty 14 = some (1,false) ∧
    require empty 13 3 = some (1,false) ∧ require empty 13 6 41 = some (1,false) := by
  repeat' first | apply And.intro | rfl

theorem correctObject :
    showAt (first 13 3) = none ∧ showAt (first 14 3) = showAt empty ∧
    showAt (first 13 4) = showAt empty ∧
    showAt (lot (.thing 13) [send 13 3 move.date]) = none ∧
    require (first 14 3) = some (1,true) ∧
    showAt late = showAt empty ∧ require late = some (0,false) ∧
    showAt {empty with title:=.inheritance 4 6 true} = none ∧
    showAt {empty with title:=.inheritance 3 6 false} = none ∧
    showAt {empty with permitted:=false} = none ∧
    snapshot empty rows openLaw none = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.TermsAcquired.Quantity.Goods
