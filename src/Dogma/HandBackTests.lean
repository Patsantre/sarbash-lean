import Dogma.HandBack
set_option autoImplicit false
namespace Dogma.Sale.Signed.HandBack.Tests

def given (n : Nat) := {pledge n with uid:=33}
def returned (n : Nat) := {hand n with uid:=55}
def release (n : Nat) : Item Release := ⟨44,88,⟨3,n⟩,⟨33,6,30⟩⟩
def file (n : Nat) (ns : List (Item Release) := []) (allKnown := true) : File :=
  ⟨book,{exampleEnd [given 3,returned 5] with cutoff:=⟨3,n⟩},ns,allKnown⟩
def closing (n : Nat) (xs : List (Item ActionOnAsset)) :=
  decideFile {(file n) with record:={exampleEnd xs with cutoff:=⟨3,n⟩}}

theorem history :
    decideFile (file 2)=some (⟨20,requested,false⟩,.waiting) ∧
    decideFile (file 3)=some (⟨20,requested,true⟩,.waiting) ∧
    decideFile (file 5)=some (⟨10,none,true⟩,.impaired) ∧
    decideFile (file 5 [] false)=some (⟨10,none,true⟩,.unclear) ∧
    decideFile (file 5 [release 4] false)=some (⟨10,none,true⟩,.free) ∧
    decideFile (file 6 [release 6])=some (⟨10,none,true⟩,.impaired) ∧
    closing 6 [returned 5]=some (⟨10,none,false⟩,.free) := by
  repeat' first | apply And.intro | rfl

def withNote (x : Item Release) := decideFile (file 6 [x])
theorem identity :
    withNote {release 4 with deal:=7}=none ∧
    withNote {release 4 with what:=⟨34,6,30⟩}=none ∧
    withNote {release 4 with what:=⟨33,7,30⟩}=none ∧
    withNote {release 4 with what:=⟨33,6,31⟩}=none ∧
    withNote {release 4 with uid:=55}=none ∧
    withNote (release 5)=none ∧ withNote (release 3)=none ∧
    closing 6 [returned 5,{returned 6 with uid:=66}]=none ∧
    closing 6 [returned 5,given 6]=none ∧
    closing 5 [returned 5,given 6]=some (⟨10,none,false⟩,.free) ∧
    closing 6 [given 3,{returned 5 with what:=⟨20,7,.giveBack,10⟩}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Sale.Signed.HandBack.Tests
