import Dogma.FeeTerms
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Unilateral.Fees.Terms.Tests

def year : Text := ⟨lease.c,.leave,true,none,2,monthly,some ⟨12,30,1⟩⟩
def first := {year with charge:={monthly with when:=.advance}}
def newPrice := {year with charge:={monthly with amount:=31},subscription:=some ⟨12,31,1⟩}
def goods := {year with charge:=inKind,subscription:=none}
def alter := {year with charge:=amend,measure:=.alter,prior:=false,subscription:=none}
def agreedOn (a b : Text) : Item Signatures := ⟨7,7,⟨2,1⟩,⟨(10,a),(20,b)⟩⟩
def bill (p : Text) (a := scenario) := assess .quotation lease p (agreedOn p p) [] a
def enough := {scenario with paid:=[item 30]}
def condition := {alter with condition:=some 77}
def event (k : Nat) : Condition := ⟨12,7,⟨5,k⟩,(10,77)⟩
def amendFor (cs : List Condition) (a := writing) :=
  assess .quotation variation condition (agreedOn condition condition) cs a

theorem edition :
    ratified .quotation lease year (agreedOn year year)=true ∧
    ratified .quotation lease first (agreedOn year first)=false ∧
    ratified .quotation lease newPrice (agreedOn year newPrice)=false ∧
    ratified .quotation lease newPrice (agreedOn newPrice newPrice)=true ∧
    ratified .quotation lease goods (agreedOn goods goods)=false ∧
    ratified .gloss lease goods (agreedOn goods goods)=true ∧
    ratified .quotation variation alter (agreedOn year alter)=false ∧
    bill {year with subscription:=some ⟨12,31,1⟩}=none ∧
    bill {year with subscription:=some ⟨11,30,1⟩}=none ∧
    bill {year with charge:={monthly with toWhom:=99}}=none := by decide

theorem annual :
    bill year=some ⟨some .leave,20,0⟩ ∧ bill first=some ⟨none,20,0⟩ ∧
    bill first enough=some ⟨some .leave,0,0⟩ ∧
    bill first {scenario with paid:=[item 30 99]}=some ⟨none,30,0⟩ ∧
    bill first {scenario with paid:=[{item 30 with time:=⟨1,1⟩}]}=none ∧
    bill first {scenario with paid:=[{item 30 with uid:=7}]}=none ∧
    bill first {scenario with paid:=[{item 30 with uid:=9}]}=none ∧
    bill first {scenario with paid:=[item 30,{item 30 with time:=⟨7,1⟩}]}=
      some ⟨some .leave,0,0⟩ ∧
    bill first {scenario with day:=⟨7,1⟩,paid:=[item 30,{item 30 with time:=⟨7,1⟩}]}=none := by
  repeat' first | apply And.intro | rfl

theorem required :
    amendFor []=none ∧ amendFor [event 0]=some ⟨some .alter,20,0⟩ ∧
    amendFor [event 1]=none ∧ amendFor [event 2]=none ∧
    amendFor [{event 0 with what:=(20,77)}]=none ∧
    amendFor [{event 0 with uid:=9}]=none ∧
    amendFor [event 0] scenario=none ∧
    assess .quotation variation alter (agreedOn alter alter) [] writing=some ⟨some .alter,20,0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Unilateral.Fees.Terms.Tests
