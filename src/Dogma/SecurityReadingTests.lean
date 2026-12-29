import Dogma.SecurityReading
import Dogma.SecuredTests
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 26000
namespace Dogma.Competition.Selected.Tests
open Replacement Replacement.Benefit Cession.Bundle
def security := {Book.cover with amount:=some 64}
def form (f : Facts) (m := Meaning.someValue) (r := Reading.explanation) (money := 0) : File :=
  ⟨f,m,r,.originalFirst,{},terms,security,money⟩
def dossier (f : Facts) : Attach.Inventory :=
  ⟨f.bond,f.t.due,true,[Attach.Tests.interest,security]⟩
def both (e : Evidence) := form (partialHelp e)
def data (e : Evidence) := dossier (partialHelp e)
def covered40 := Both.mk ⟨60,4⟩ ⟨0,0⟩ ⟨0,36⟩
def next31 := Both.mk ⟨60,4⟩ ⟨0,31⟩ ⟨0,5⟩

theorem actual :
    issue .explanation (partialHelp .conflict) {} terms≠none ∧
    cleared .explanation (partialHelp .conflict) {} terms=none ∧
    onRights .originalFirst (partialHelp .conflict) .explanation {} terms 64 0=[] ∧
    Book.usingSecurity .originalFirst (partialHelp .conflict) .explanation {} terms security 0=[] ∧
    Attach.audit .explanation (partialHelp .conflict) {} terms (data .conflict)=none ∧
    inventory (both .conflict) (data .conflict)=[] ∧
    inspect (both .conflict)=(none,none,[]) ∧ divide (both .yes)=[] ∧
    covered40∈divide (both .no) ∧ covered40∈divide (both .unknown) ∧
    covered40∈inventory (both .no) (data .no) ∧ covered40∈inventory (both .unknown) (data .unknown) ∧
    inventory (both .no) {data .no with complete:=false}=[] ∧
    inventory (both .no) {data .no with entries:=[Attach.Tests.interest,Book.cover]}=[] ∧
    next31∈inventory {both .no with funds:=31} (data .no) := by decide

def gift := {partialHelp .no with gift:=some ⟨30,10,7,true,true⟩,independentInterest:=false}
def refund (e : Evidence) := {partialHelp e with otherCompensation:=10}

theorem meaning :
    inspect (form gift)=(some .noTransfer,none,[]) ∧
    covered40∈divide (form gift .someValue .quotation) ∧
    inspect (form (refund .yes))=(some .notDetermined,none,[]) ∧
    inspect (form (refund .yes) .equivalent .splitAmount)=(none,none,[]) ∧
    inspect (form (refund .no) .someValue .splitAmount)=(none,none,[]) ∧
    Both.mk ⟨60,4⟩ ⟨0,0⟩ ⟨0,26⟩∈divide (form (refund .yes) .someValue .splitAmount) ∧
    Both.mk ⟨60,4⟩ ⟨0,0⟩ ⟨0,26⟩∈divide (form (refund .no) .equivalent .splitAmount) ∧
    Both.mk ⟨60,4⟩ ⟨0,26⟩ ⟨0,0⟩∈divide (form (refund .no) .equivalent .splitAmount 50) := by decide
end Dogma.Competition.Selected.Tests
