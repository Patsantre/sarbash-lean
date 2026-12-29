import Dogma.CessionTermsStop
import Dogma.CessionTermsAtTrials


set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace Dogma.Cession.TermsAt.Stop.Tests

def due : Moment := ⟨8,1⟩
def sale : Move := ⟨19,17,7,2,3,6,⟨5,1⟩⟩
def debt : Right := ⟨⟨7,17,21,.agreement,2,3,.doAct,.money 1,100⟩,.ordinary,⟨due,none,none⟩⟩
def tx (n : Nat) (d : Moment) : Item Delivery := ⟨31,17,d,⟨7,2,3,.money 1,n⟩⟩
def paid := tx 30 ⟨4,0⟩
def base : File := ⟨debt,[paid],Mail.Trials.inbox [Mail.Trials.letter sale 3 7 1],
  sale,true,true,true,due,true⟩
def clear : Rules := ⟨.no,.no,false⟩

def request : Demand := ⟨6,2,.doAct,.money 1,70⟩
def site (n : Nat) (k : Nat) (_t : Moment) := n == k
def rule (n : Nat) (d : Option Moment) : Clause Nat :=
  ⟨identify debt,3,⟨3,0⟩,d,n⟩
def untilAt (t : Moment) := [rule 41 (some t)]
def was (t : Moment) :=
  (decideAt base (contents 3 (untilAt t)) clear).map (exercise (site 42) due request)
def now (xs : List (Clause Nat)) (n := 42) (t := due) :=
  inspect base xs clear (site n) t request
def balance (xs : List (Clause Nat)) :=
  (transfer base xs clear).map fun a =>
    (a.acquired.current.b.creditor,a.acquired.current.b.units,a.terms.other)

theorem sameRights :
    was due = some false ∧ was ⟨8,2⟩ = some false ∧
    now (untilAt due) = some true ∧ now (untilAt ⟨8,2⟩) = some false ∧
    now (untilAt ⟨8,2⟩) 42 ⟨8,2⟩ = some true ∧
    now (untilAt ⟨8,2⟩) 41 = some true ∧
    balance (untilAt due) = some (6,70,[⟨41,some due⟩]) ∧
    balance (untilAt ⟨8,2⟩) = some (6,70,[⟨41,some ⟨8,2⟩⟩]) := by
  repeat' first | apply And.intro | rfl

def both := [rule 41 (some due),rule 42 none]
def later := {rule 41 none with starts:=⟨5,2⟩}

theorem several :
    now both = some true ∧ now both 41 = some false ∧ now [rule 41 none] = some false ∧
    now (later::both) = some true ∧ now [] 42 ⟨8,0⟩ = some false ∧
    inspect base both clear (site 42) due {request with byWhom:=3} = some false ∧
    inspect base both clear (site 42) due {request with quantity:=100} = some false ∧
    inspect base both {clear with contract:=.unknown} (site 42) due request = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.TermsAt.Stop.Tests
