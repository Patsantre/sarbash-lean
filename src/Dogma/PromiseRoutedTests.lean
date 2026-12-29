import Dogma.PromiseRouted
import Dogma.PromiseChoiceTests
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
namespace Dogma.Personal.Routes.Choice.Path.Cases
open Tape
open Choice.Tests (ask fact)
def two : Item Action :=
  ⟨10,11,⟨6,6⟩,.together ⟨1,0,7,1,70⟩ ⟨1,2,41,1,70⟩⟩
def quiet := {ask 10 with prior:=none}
def result (e : Evidence) (k:=quiet) (t:=Moment.mk 6 6) :=
  purchaseCase purchase 41 k .uncovered e t [two]
def openFile : Outcome := ⟨.regular,some 70,some ⟨⟨70,70⟩,0,0⟩⟩

theorem special :
    result .no=some [openFile] ∧
    result .yes=some [⟨.statute,some 0,none⟩] ∧
    result .unknown=some [openFile,⟨.statute,some 0,none⟩] ∧
    result .conflict=some [] ∧
    result .yes (ask 10)=some [⟨.statute,some 20,none⟩] ∧
    result .unknown (ask 10)=some [openFile,⟨.statute,some 20,none⟩] ∧
    result .unknown {ask 10 with means:=none}=some [openFile,⟨.statute,none,none⟩] ∧
    purchaseCase purchase 7 quiet .uncovered .no ⟨6,6⟩ [two]=none := by
  repeat' first | apply And.intro | rfl

def pair : Item Action :=
  ⟨11,17,⟨6,6⟩,.together ⟨1,2,7,1,100⟩ ⟨1,3,100,1,100⟩⟩
def noRule := {Parts.deal with guaranty:={Parts.deal.guaranty with route:=.solidary}}
def run (e : Evidence) (c:=noRule) := byPact c fact .uncovered e ⟨6,6⟩ [pair]
def ready : Outcome := ⟨.regular,some 100,some ⟨⟨100,100⟩,0,0⟩⟩
theorem writing :
    run .no=some [ready] ∧ run .yes=some [⟨.statute,some 20,none⟩] ∧
    run .no Parts.deal=some [⟨.pact,some 20,none⟩] ∧
    run .unknown Parts.deal=some [⟨.pact,some 20,none⟩,⟨.statute,some 20,none⟩] ∧
    run .unknown=some [ready,⟨.statute,some 20,none⟩] ∧
    run .no {noRule with guaranty:={noRule.guaranty with id:=7}}=none ∧
    run .yes {Parts.deal with guaranty:={Parts.deal.guaranty with id:=7}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Routes.Choice.Path.Cases
