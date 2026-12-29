import Dogma.RankedDate
set_option autoImplicit false
namespace Dogma.Priority.Date.Tests
open Third.Contractual

def ask (b : Bond) : Item DemandTime.Call :=
  ⟨33,b.deal,⟨3,1⟩,⟨b.key,b.creditor,b.debtor,some ⟨5,1⟩⟩⟩
def path (o : Origin) (b : Bond) : File :=
  ⟨o,b,⟨15,1⟩,[ask b],[⟨.law,7⟩]⟩
def guaranteed := path (.contract papers noneFound) surety
def repair : Bond := ⟨1,7,1,.injury,10,20,.doAct,.money 1,100⟩
def broken := path (.harm One.harm gap) repair
def later (b : Bond) := {ask b with uid:=34,time:=⟨4,1⟩,what:={(ask b).what with received:=some ⟨6,1⟩}}

theorem twoOrigins :
    dates guaranteed .presentation=some [10] ∧ dates guaranteed .receipt=some [12] ∧
    dates broken .presentation=some [10] ∧ dates broken .receipt=some [12] ∧
    dates {broken with requests:=[ask repair,later repair]} .receipt=some [12] ∧
    dates {broken with horizon:=⟨5,0⟩} .receipt=some [] ∧
    dates {broken with requests:=[ask surety]} .receipt=some [] ∧
    dates {guaranteed with requests:=[{ask surety with time:=⟨2,1⟩}]} .receipt=none ∧
    dates {guaranteed with requests:=[{ask surety with uid:=2}]} .receipt=none := by
  repeat' first | apply And.intro | rfl

theorem selection :
    dates {broken with basis:=.harm One.harm {gap with clashWithNature:=true}} .receipt=none ∧
    dates {broken with basis:=.harm One.harm {gap with specific:=.unknown}} .receipt=none ∧
    dates {broken with claim:=surety} .receipt=none ∧
    dates {guaranteed with basis:=.contract {papers with papers:=[]} noneFound} .receipt=none ∧
    dates {guaranteed with basis:=.contract papers {noneFound with contract:=.resolved ⟨9,1⟩}}
      .receipt=none := by
  repeat' first | apply And.intro | rfl

def offer (b : Bond) (day : Nat) (place := 7) : Quality.Event :=
  ⟨⟨37,b.deal,⟨day,1⟩,⟨b.key,b.debtor,b.creditor,b.object,b.units⟩⟩,place,false⟩
theorem last :
    finalDay guaranteed .receipt (offer surety 12)=some true ∧
    finalDay broken .receipt (offer repair 12)=some true ∧
    finalDay broken .presentation (offer repair 12)=some false ∧
    finalDay broken .receipt (offer repair 13)=some false ∧
    finalDay broken .receipt (offer repair 12 8)=some false ∧
    finalDay broken .receipt (offer surety 12)=some false ∧
    finalDay {broken with requests:=[]} .receipt (offer repair 12)=none ∧
    finalDay broken .receipt (offer {repair with units:=99} 12)=some false := by
  repeat' first | apply And.intro | rfl
end Dogma.Priority.Date.Tests
