import Dogma.TeamVersion
import Dogma.TeamDefaultTests
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace Dogma.Personal.Team.Book.Edition.Tests
open Cases

def note : Form :=
  ⟨⟨loan 7 84,[2,3,4],76⟩,[⟨2,13⟩,⟨3,31⟩,⟨4,40⟩],true,.silent⟩
def rewrite := {note with parts:=[⟨2,13⟩,⟨3,29⟩,⟨4,42⟩]}
def second (f : Form) := (signed f).map fun x =>
  {x with uid:=10+x.uid,time:=⟨2,x.uid⟩}
def both := signed note ++ second rewrite
def paid5 (i : Person) := if i=2 then 5 else 0
def check (v : Form) (force : Option Form) (s := both) (u := Moment.mk 4 0) :=
  Edition.quote v s u force [3] paid5

theorem conflict :
    available note both ⟨4,0⟩ [3] paid5=some 31 ∧
    available rewrite both ⟨4,0⟩ [3] paid5=some 29 ∧
    check note none=none ∧ check rewrite none=none ∧
    check note (some note)=some 31 ∧ check rewrite (some note)=none ∧
    check note (some rewrite)=none ∧ check rewrite (some rewrite)=some 29 := by
  repeat' first | apply And.intro | rfl

theorem unfinished :
    check note none both ⟨2,3⟩=some 31 ∧
    check rewrite (some rewrite) both ⟨2,3⟩=none ∧
    check rewrite (some rewrite) (signed note)=none ∧
    check note none (signed note ++ second {rewrite with header:={rewrite.header with clause:=80}})=some 31 ∧
    Edition.quote note (signed note) ⟨4,0⟩ none [3,4] paid5=some 71 ∧
    Edition.quote note (signed note) ⟨4,0⟩ none [3,4,0] paid5=some 79 := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Team.Book.Edition.Tests
