import Dogma.FreeContract
set_option autoImplicit false
namespace Dogma.Origin.Freedom.Tests

def ordinary : Form := ⟨.report,.pay⟩
def alternative : Form := ⟨.checkRisk,.contribute⟩
def clause : Clause := ⟨ordinary,4,true⟩
def seven : Draft := ⟨1,7,3,4,5,ordinary,31,7,20,1⟩
def proposal : Draft := {seven with form:=alternative}
def file (d : Draft) : File := ⟨both,[d],[clause],true,some true⟩
def four := {seven with units:=4}

theorem standard :
    decideText (file four) = some (four,.standard) ∧
    decideText (file seven) = some (seven,.different 4) ∧
    decideText (file {seven with topic:=32}) = some ({seven with topic:=32},.different 4) ∧
    decideText {file seven with clauses:=[{clause with mayVary:=false}]} = none ∧
    decideText {file four with clauses:=[{clause with mayVary:=false}]} =
      some (four,.standard) ∧
    decideText {file seven with clauses:=[clause,{clause with mayVary:=false}]} = none := by decide

theorem newForm :
    decideText (file proposal) = some (proposal,.novel) ∧
    (duty both proposal).matches ⟨20,10,.doAct,.check 31,7⟩=true ∧
    (exchange both proposal).matches ⟨10,20,.doAct,.contribution 1,20⟩=true ∧
    decideText {file proposal with complete:=false} = none ∧
    decideText {file proposal with permitted:=none} = none ∧
    decideText {file proposal with permitted:=some false} = none ∧
    decideText {file proposal with meeting:={both with votes:=[⟨10,1⟩]}} = none ∧
    decideText {file proposal with meeting:={both with votes:=[⟨10,1⟩,⟨20,2⟩]}} = none ∧
    decideText {file proposal with papers:=[seven,proposal]} = none ∧
    decideText (file {proposal with main:=5}) = none := by decide
end Dogma.Origin.Freedom.Tests
