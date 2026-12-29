import Dogma.BilateralPersons
set_option autoImplicit false
set_option maxHeartbeats 5100000
namespace Dogma.Bilateral.Sides.Tests

def ab : Pair := ⟨⟨10,[11]⟩,⟨20,[21]⟩⟩
def row (k p q : Nat) : Link :=
  ⟨{primary with deal:=56,key:=k,debtor:=p,creditor:=q},.main⟩
def ring := [row 1 10 20,row 2 20 11,row 3 11 21,row 4 21 10]

theorem four :
    inspect ab 56 .allDuties ring=some true ∧
    strict ab 56 .allDuties ring=true ∧
    twoSided 56 10 20 .allDuties ring=false ∧
    twoSided 56 11 20 .allDuties ring=false ∧
    twoSided 56 10 21 .allDuties ring=false ∧
    twoSided 56 11 21 .allDuties ring=false ∧
    reciprocal ab 56 ring false=some false ∧ reciprocal ab 56 ring true=some true := by decide

def different := [row 1 10 20,row 2 21 11]
def subsidiary := [row 1 10 20,{row 2 21 11 with role:=.supporting}]
def out := {row 2 21 11 with duty:={ (row 2 21 11).duty with deal:=57}}

theorem limits :
    inspect ab 56 .allDuties different=some true ∧
    strict ab 56 .allDuties different=false ∧
    inspect ab 56 .performances subsidiary=some false ∧
    inspect ab 56 .allDuties subsidiary=some true ∧
    inspect ab 56 .allDuties [row 1 10 20,out]=some false ∧
    inspect ab 56 .allDuties (row 1 10 20::ring)=some true ∧
    inspect ab 56 .allDuties (row 1 11 20::ring)=none ∧
    inspect ab 56 .allDuties (row 5 10 11::ring)=none ∧
    inspect ab 56 .allDuties (row 5 10 22::ring)=none ∧
    inspect {ab with right:=⟨20,[21,11]⟩} 56 .allDuties ring=none ∧
    inspect {ab with right:=⟨20,[21,21]⟩} 56 .allDuties ring=none ∧
    inspect (pair 10 20) 7 .allDuties (roles true)=some true ∧
    inspect (pair 10 20) 7 .performances (roles true)=some false := by decide
end Dogma.Bilateral.Sides.Tests
