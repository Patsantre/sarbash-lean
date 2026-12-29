import Dogma.PaperChallenge
set_option autoImplicit false
namespace Dogma.Receipt.Challenge.Tests
open Bilateral Bilateral.History Bilateral.History.Trial

def sheet : Original := ⟨primary,paper⟩
def found : Location := ⟨6,10,⟨1,4⟩,true⟩
def p : Proof := ⟨primary,20,paper,found,⟨1,4⟩,some (⟨1,5⟩,.yes)⟩
def askAt (i : Nat) := file {first with cut:=⟨1,i⟩} sheet found
def given := askAt 5

theorem time :
    askAt 3 p=some (⟨40,40,0⟩,.noInference) ∧
    askAt 4 p=some (⟨40,40,0⟩,.presumedEnded) ∧
    given p=some (⟨40,40,0⟩,.rebutted) ∧
    given {p with decision:=none}=some (⟨40,40,0⟩,.presumedEnded) ∧
    given {p with decision:=some (⟨1,5⟩,.no)}=some (⟨40,40,0⟩,.presumedEnded) ∧
    given {p with decision:=some (⟨1,5⟩,.conflict)}=some (⟨40,40,0⟩,.contested) ∧
    given {p with submitted:=⟨1,6⟩}=some (⟨40,40,0⟩,.presumedEnded) := by
  repeat' first | apply And.intro | rfl

theorem who :
    given {p with author:=21}=some (⟨40,40,0⟩,.presumedEnded) ∧
    given {p with subject:={primary with source:=9}}=some (⟨40,40,0⟩,.presumedEnded) ∧
    given {p with deed:={paper with number:=7}}=some (⟨40,40,0⟩,.presumedEnded) ∧
    given {p with position:={found with found:=⟨1,3⟩}}=some (⟨40,40,0⟩,.presumedEnded) ∧
    file first sheet {found with original:=false} p=some (⟨40,40,0⟩,.noInference) ∧
    file first {sheet with bond:={primary with source:=9}} found p=none ∧
    file second sheet {found with heldBy:=20} p=some (⟨80,0,0⟩,.typicalUnpaid) ∧
    file second sheet {found with heldBy:=31} p=some (⟨80,0,0⟩,.noInference) := by
  repeat' first | apply And.intro | rfl

end Dogma.Receipt.Challenge.Tests
