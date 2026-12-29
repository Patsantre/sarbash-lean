import Dogma.TeamConservation
import Dogma.TeamDefaultTests

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8000
namespace Dogma.Personal.Team.Book.Account
open Cases
namespace Tests

def line (i from_ slot amount : Nat) (sent := true) (to_ := 1) (c := 1) : Line :=
  ⟨100+i,11,⟨4,i⟩,⟨slot,⟨7,from_,to_,.money c,amount⟩,sent⟩⟩

def due (v : Form) (ps : List Person) (ts : List Line) (cut := 7) :=
  run v (signed v) ⟨4,0⟩ ⟨4,cut⟩ ps ts

def a := line 1 2 2 13
def b := line 2 3 2 12
def c := line 3 0 2 12

theorem paidOnce :
    due quarters [3] [a]=some 25 ∧ due commonPart [3] [a]=some 12 ∧
    due commonPart [3] [a,b] 1=some 12 ∧ due commonPart [3] [a,b] 2=some 0 ∧
    due quarters [3] [a,b]=none ∧ due commonPart [0] [a,b]=some 75 ∧
    due quarters [2] [a,c]=some 0 ∧ due quarters [3] [a,c]=some 25 ∧
    due commonPart [0] [a,b,c]=none ∧ due commonPart [0] [a,line 2 3 2 13]=none ∧
    due commonPart [0] [a,line 2 3 2 13 false]=some 87 ∧
    due commonPart [0] [a,a]=none ∧ due commonPart [0] [a,{b with uid:=a.uid}]=none := by
  repeat' first | apply And.intro | rfl

theorem identity :
    due solid [3] [a]=some 87 ∧ due solid [2] [a,b]=some 75 ∧
    due solid [3] [line 1 3 2 13 true 4]=none ∧
    due solid [3] [line 1 3 2 13 true 1 2]=none ∧
    due solid [3] [line 1 8 2 13]=none ∧ due solid [3] [line 1 3 9 13]=none ∧
    due solid [3] [line 0 3 2 13]=none ∧ due solid [3] [{a with uid:=1}]=none ∧
    due solid [3] [{a with deal:=12}]=none ∧ due solid [3] [b,a]=none ∧
    due solid [3] [line 1 3 2 25,line 2 3 3 25,line 3 3 4 25,line 4 3 5 25]=some 0 ∧
    due solid [3] [line 1 3 2 25,line 2 3 3 25 false,line 3 3 4 25,line 4 3 5 25]=some 25 := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Personal.Team.Book.Account
