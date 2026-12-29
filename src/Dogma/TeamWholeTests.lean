import Dogma.TeamWholeLedger
import Dogma.TeamCashTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
namespace Dogma.Personal.Team.Book.Account.Whole.Cases
open Book.Cases (signed sign solid quarters)
open Account.Tests (line)

def one (xs := [2,3,4]) : Form := ⟨⟨loan 7 1,xs,76⟩,[],false,.silent⟩
def three := one [2,3,4]
def two := one [2,3]
def ask (v : Form) (who : List Person) (ts : List Line := []) (k := 2) :=
  Whole.run v (signed v) ⟨4,0⟩ ⟨4,k⟩ who ts none

theorem together :
    united two (signed two) ⟨4,0⟩=false ∧ complete two (signed two) ⟨4,0⟩=true ∧
    ask two [2]=some 1 ∧ ask two [3]=some 1 ∧ ask two [2,3]=some 1 ∧
    ask three [2]=some 1 ∧ ask three [2,4]=some 1 ∧ ask three [2,3,4]=some 1 ∧
    ask three [4,4,2]=some 1 ∧ ask three []=none ∧ ask three [2,5]=none ∧
    ask three [1]=none ∧ ask (one [2,2]) [2]=none ∧ ask (one [2]) [2]=none ∧
    ask {three with limited:=true} [2]=none ∧ ask quarters [2]=none ∧
    Whole.run three (signed two) ⟨4,0⟩ ⟨4,1⟩ [2] [] none=none := by
  repeat' first | apply And.intro | rfl

def coin := wire ⟨101,11,⟨4,1⟩,⟨7,3,1,.money 1,1⟩⟩ true

theorem last :
    ask three [2,4] [coin] 0=some 1 ∧ ask three [2,4] [coin] 1=some 0 ∧
    ask three [2] [line 1 3 3 1]=some 0 ∧ ask three [2] [line 1 3 8 1]=some 0 ∧
    ask three [2] [line 1 0 7 1]=some 0 ∧ ask three [2] [line 1 3 3 1 false]=some 1 ∧
    ask three [2] [line 1 6 3 1]=none ∧ ask three [2] [line 1 2 3 1 true 9]=none ∧
    ask three [2] [line 1 2 3 1 true 1 9]=none ∧
    ask three [2] [coin,coin]=none ∧ ask three [2] [coin,line 2 4 1 1]=none ∧
    ask three [2] [{coin with uid:=3}]=none ∧ ask three [2] [line 0 3 3 1]=none ∧
    ask solid [2,5] [line 1 3 2 13]=some 87 := by
  repeat' first | apply And.intro | rfl

def blank := {solid with parts:=[]}
def both := (signed solid) ++ ((signed blank).map fun i =>
  {i with time:=⟨2,i.uid⟩,uid:=i.uid+10})
def choiceOf (v : Form) (force : Option Form) :=
  Whole.run v both ⟨4,0⟩ ⟨4,2⟩ [2] [line 1 3 2 13] force

theorem competing :
    choiceOf solid none=none ∧ choiceOf blank none=none ∧
    choiceOf solid (some solid)=some 87 ∧ choiceOf blank (some blank)=some 87 ∧
    choiceOf solid (some blank)=none ∧ choiceOf blank (some solid)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Team.Book.Account.Whole.Cases
