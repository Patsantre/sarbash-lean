import Dogma.NegotiationTime
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 9100000
namespace Dogma.Faith.Negotiations.PriceUse.Duration.Tests
def sent : Negotiations.Act := ⟨71,7,⟨1,0⟩,⟨11,22,.text 1⟩⟩
def signed : Negotiations.Act := ⟨72,7,⟨2,0⟩,⟨22,11,.signature 1⟩⟩
def closed : Negotiations.Act := ⟨73,7,⟨2,1⟩,⟨11,22,.contract⟩⟩
def pact : Interest.Agreement := ⟨closed,1,71,72⟩
def cited : Interest.Use := ⟨⟨74,7,⟨3,0⟩,⟨1,71,11,22⟩⟩,73,.unknown⟩

def fact (h e : Evidence) : Interest.File :=
  ⟨⟨7,11,22,.obligation⟩,⟨4,0⟩,[sent,signed,closed],sent,⟨71,1,true,h⟩,some pact,
    some {cited with ownAdvantage:=e}⟩
def x : Input := ⟨fact .yes .yes,.yes,[.profitByReading],.unknown,⟨100,100,11⟩,none⟩
def unproved := {x with file:=fact .yes .unknown}
def pay : Bond := ⟨18,7,1,.agreement,11,22,.doAct,.money 1,100⟩
def later : Shift := ⟨pay,71,1,74,⟨6,1⟩,⟨6,2⟩⟩
def creditor := {later with obligation:={pay with debtor:=22,creditor:=11}}
def result (z : Input) (y : Shift) (s := true) :=
  (report z y s).map fun rs => rs.map fun r =>
    (r.author.formalArgument,r.author.intendedLure,r.author.possibleReproach,r.allocatedToWriter,r.received)
theorem extension :
    PriceUse.report x true=some [] ∧
    result x later=some [(true,true,true,0,none)] ∧
    result x later false=some [(true,true,true,0,none)] ∧
    result x creditor=some [] ∧
    result unproved creditor=some [(true,true,false,0,none)] ∧
    result unproved {creditor with invoked:=⟨6,0⟩}=some [(true,true,true,0,none)] ∧
    result unproved {later with invoked:=⟨6,1⟩}=some [(true,true,false,0,none)] := by
  repeat' first | apply And.intro | rfl

def noPlan := {x with file:=fact .no .yes,aims:=[]}
theorem boundary :
    result noPlan later true=some [(true,false,false,0,none)] ∧
    result noPlan later false=some [(true,false,true,0,none)] ∧
    result x {later with act:=75}=none ∧ result x {later with version:=2}=none ∧
    result x {later with obligation:={pay with creditor:=33}}=none ∧
    result x {later with obligation:={pay with deal:=8}}=none ∧
    result {x with price:={x.price with claimed:=130}} later=none ∧
    result {x with file:={x.file with accepted:=some {pact with text:=2}}} later=
      some [(false,true,false,0,none)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Faith.Negotiations.PriceUse.Duration.Tests
