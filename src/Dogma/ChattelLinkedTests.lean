import Dogma.ChattelLinkedOrder
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Dogma.Redress.Chattel.PersonOrder.Linked.Trial
def desk : File := ⟨2,42,⟨10,0⟩⟩
def claim (p i lo hi n : Nat) : Claim :=
  ⟨⟨i,i+10,i+20,.agreement,2,p,.doAct,.thing 42,1⟩,42,.owner,true,true,i+30,
   ⟨lo,0⟩,⟨hi,0⟩,⟨8,1⟩,some ⟨9,n⟩⟩
def six := claim 6 61 2 4 2
def seven := claim 7 71 3 5 1
def pair := [six,seven]
def line (d e : Nat) : Scene := [(61,⟨d,0⟩),(71,⟨e,0⟩)]
def tied := [line 2 3,line 4 5]
def crossed := [line 2 5,line 4 3]
def test (k : ProofState) (js : List Scene) (b:=true) :=
  Linked.general .possible .breached .mature k desk pair js b
theorem edges :
    PersonOrder.general .possible .breached .mature .impossible desk pair=some (7,.suit) ∧
    test .pending tied=some (6,.creation) ∧ test .impossible tied=some (6,.creation) ∧
    test .pending crossed=none ∧ test .impossible crossed=some (7,.suit) ∧
    test .impossible [line 2 3,[(71,⟨5,0⟩),(61,⟨4,0⟩)]]=some (6,.creation) := by
  repeat' first | apply And.intro | rfl

theorem invalid :
    test .impossible []=none ∧ test .impossible tied false=none ∧
    test .impossible [[(61,⟨2,0⟩)]]=none ∧
    test .impossible [(61,⟨2,0⟩)::line 2 3]=none ∧
    test .impossible [(81,⟨3,0⟩)::line 2 3]=none ∧
    test .impossible [line 2 3,line 1 4]=none ∧
    Linked.general .everyone .breached .mature .impossible desk [six,seven,six] tied true=none := by
  repeat' first | apply And.intro | rfl

def x := claim 6 61 2 5 2
def y := claim 7 71 4 6 1
def z := claim 8 81 3 5 0
def triple := [x,y,z]
def assignments (t u : Nat) : List Scene :=
  [(81,⟨t,0⟩)::line 2 6,(81,⟨u,0⟩)::line 5 4]
def poll (js : List Scene) (a : Price.Queue.First.Reach) :=
  Linked.general a .breached .mature .impossible desk triple js true
theorem reversed :
    candidates triple=triple ∧ pool triple (assignments 3 5)=[x,y] ∧
    pool triple (assignments 5 3)=[x,z] ∧
    PersonOrder.general .possible .breached .mature .impossible desk triple=some (8,.suit) ∧
    poll (assignments 3 5) .possible=some (7,.suit) ∧
    poll (assignments 3 5) .everyone=some (8,.suit) ∧
    poll (assignments 5 3) .possible=some (8,.suit) ∧
    poll (assignments 5 3) .everyone=some (8,.suit) := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Chattel.PersonOrder.Linked.Trial
