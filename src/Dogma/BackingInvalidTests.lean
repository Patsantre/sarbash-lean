import Dogma.BackingInvalid
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 13000000
namespace Dogma.Backing.Return.Mortgage.Tests
open Return.Tests (asOf tested collect onSchedule)
open Forms (advance)
def regular : Form := ⟨advance,true,true,true,60⟩
def omitted := {regular with certified:=false}
def x : Transaction := ⟨tested,100,collect,asOf 10,.yes⟩
def showTerms (v : Reading) (a : Transaction) (f : Form) :=
  (answers v a f).map fun q => (q.1,q.2.map fun y => (y.1.basis,y.1.balance,y.1.due,y.2))

theorem compare :
    showTerms .relative x regular=[(true,some (.contract,80,80,some 60))] ∧
    showTerms .relative x omitted=[(true,some (.contract,80,80,some 0))] ∧
    showTerms .relative x {omitted with required:=false}=[(true,some (.contract,80,80,some 60))] ∧
    showTerms .relative x {regular with named:={advance with deal:=99}}=[(true,some (.contract,80,80,none))] ∧
    showTerms .relative {x with due:=40} regular=[(true,some (.contract,80,20,some 20))] ∧
    showTerms .relative {x with lane:=onSchedule} regular=[(true,some (.contract,0,0,some 0))] ∧
    showTerms .relative {x with binding:=.no} regular=[(false,some (.restitution,80,80,some 60))] ∧
    showTerms .relative {x with binding:=.no} omitted=[(false,some (.restitution,80,80,some 0))] ∧
    showTerms .strict {x with binding:=.no} regular=[(false,some (.restitution,80,80,some 0))] ∧
    showTerms .relative {x with binding:=.unknown,asOf:=asOf 7} regular=
      [(false,some (.restitution,80,0,some 0)),(true,some (.contract,80,80,some 60))] ∧
    showTerms .relative {x with binding:=.conflict} regular=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Backing.Return.Mortgage.Tests
