import Dogma.AgreementAfter
set_option autoImplicit false
namespace Dogma.EndScope.Advance.Tests

def debt : Bond := ⟨9,8,2,.agreement,10,20,.doAct,.money 1,60⟩
def advance : Item Delivery := ⟨5,8,⟨11,9⟩,⟨9,10,20,.money 1,60⟩⟩
def original (w : Option Bool) : Reference :=
  ⟨delivery.debt,delivery.units,debt,advance,
    {pact with subjects:=[line cash,line delivery w]}⟩
def time : Moment := ⟨12,0⟩
def given := original (some true)
def outcome (d : Reference) (c : After) := decideReturn d delivery advance time c

theorem separateTerms :
    outcome given {}=some (1,.yes) ∧
    outcome (original none) {}=some (1,.unknown) ∧
    outcome (original none) {terms:=some true}=some (1,.unknown) ∧
    outcome (original none) {implied:=some true}=some (1,.yes) ∧
    outcome given {restrictions:=⟨true,false⟩}=some (1,.unknown) ∧
    outcome given {restrictions:=⟨false,true⟩}=some (1,.unknown) ∧
    outcome given {statute:=some false}=some (1,.conflict) ∧
    outcome given {statute:=some false,restrictions:=⟨true,false⟩}=some (1,.no) ∧
    outcome (original (some false)) {inherent:=some true,restrictions:=⟨false,true⟩}=
      some (1,.yes) := by
  repeat' first | apply And.intro | rfl

theorem rejects :
    decideReturn given {delivery with restrictions:=⟨true,false⟩} advance time {}=none ∧
    outcome {given with pact:={given.pact with byQ:=false}} {}=none ∧
    outcome {given with segment:=⟨1,3⟩} {}=none ∧
    outcome {given with price:={debt with key:=8}} {}=none ∧
    outcome {given with price:={debt with source:=5}} {}=none ∧
    outcome {given with paid:={advance with uid:=6}} {}=none ∧
    decideReturn given delivery advance ⟨11,9⟩ {}=none ∧
    (let e := {advance with time:=time}
     decideReturn {given with paid:=e} delivery e time {}=none) ∧
    (let e := {advance with what:={advance.what with recipient:=30}}
     decideReturn {given with paid:=e} delivery e time {}=none) := by
  repeat' first | apply And.intro | rfl

end Dogma.EndScope.Advance.Tests
