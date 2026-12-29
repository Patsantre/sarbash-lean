import Dogma.FamilyOutcome
import Dogma.MilestoneTrials
set_option autoImplicit false
namespace Dogma.Mercy.Family.Tests
open Milestones.Tests (terms loan cut outsider)

def drive : Story :=
  ⟨loan,{terms 90 with purpose:=⟨false,false,true⟩},
    ⟨3,2,.yes,loan,.automobile,.no⟩,.unknown,.yes,cut,[]⟩

def book := findings .asTold
def records := findings .testimony
def yes : Finding := ⟨true,true,90,true⟩
def no : Finding := ⟨false,true,90,false⟩

theorem intent :
    book drive=[yes] ∧ records drive=[no,yes] ∧
    book {drive with directPurpose:=.no}=[no] ∧
    book {drive with directPurpose:=.conflict}=[] ∧
    book {drive with p:=terms 90}=[yes] ∧
    book {drive with p:={drive.p with debtorYes:=false}}=[⟨true,true,0,false⟩] ∧
    book {drive with outsiders:=[outsider]}=[⟨true,true,0,false⟩] ∧
    book {drive with permission:=.no}=[⟨true,false,0,false⟩] ∧
    book {drive with permission:=.unknown}=[⟨true,false,0,false⟩,yes] ∧
    records {drive with permission:=.no}=[⟨false,false,90,false⟩,⟨true,false,0,false⟩] := by
  repeat' first | apply And.intro | rfl

def instead (w : Household) := book {drive with who:=w}
theorem differsOneFact :
    instead {drive.who with purpose:=.other}=[no,yes] ∧
    instead {drive.who with father:=4}=[no,yes] ∧
    instead {drive.who with daughter:=1}=[no,yes] ∧
    instead {drive.who with adult:=.unknown}=[no,yes] ∧
    instead {drive.who with reciprocalCondition:=.yes}=[no,yes] ∧
    instead {drive.who with loan:={loan with source:=22}}=[no,yes] ∧
    book {drive with p:={drive.p with toDebtor:=4}}=
      [⟨false,true,0,false⟩,⟨true,true,0,false⟩] ∧
    book {drive with p:=terms 60}=[⟨false,true,60,false⟩,⟨true,true,60,true⟩] := by
  repeat' first | apply And.intro | rfl
end Dogma.Mercy.Family.Tests
