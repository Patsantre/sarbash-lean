import Dogma.SpecificHelp
set_option autoImplicit false
namespace Dogma.Faith.Help.Tests

def subject (k : Key) (m : Need) (rs : List (Item Reply)) (complete := true) : Dossier :=
  ⟨examplePart,⟨4,7,⟨2,1⟩,⟨10,20,k,m⟩⟩,⟨2,4⟩,rs,complete⟩
def done (k : Key) (a : Act) : Item Reply := ⟨5,7,⟨2,2⟩,⟨4,k,⟨10,20,a⟩,true⟩⟩
def counts : Meter := ⟨10,11,10,40,1,20,true⟩
def checked := done 61 .verifyUser
def net (m : Meter) (a : Item Reply := checked) :=
  answer (subject 61 (.service m) [a]) writer

theorem access :
    net counts=some .shown ∧ net counts (done 62 .verifyUser)=some .unshown ∧
    net {counts with doubt:=false}=some .outside ∧
    net {counts with second:=12}=some .outside ∧
    net {counts with recent:=30}=some .outside ∧
    net {counts with recent:=31}=some .shown ∧
    net counts {checked with deal:=8}=some .unshown := by
  repeat' first | apply And.intro | rfl

def notice := done 71 .warn
def sent (a : Item Reply) := answer (subject 71 (.factory true true true) [a]) writer
theorem workshop :
    sent notice=some .shown ∧ sent (done 72 .warn)=some .unshown ∧
    sent {notice with what:={notice.what with conduct:=⟨20,10,.warn⟩}}=some .unshown ∧
    sent (done 71 .verifyUser)=some .unshown ∧
    answer (subject 71 (.factory true true false) [notice]) writer=some .outside ∧
    answer (subject 71 (.factory true true true) [] false) writer=some .openRecord ∧
    sent {notice with time:=⟨2,1⟩}=none := by
  repeat' first | apply And.intro | rfl

def hot := done 81 .explainHeating
def lease (a : Item Reply) := subject 81 (.rental true true true true) [a]
def second (a : Item Reply) := {(lease a) with
  start:={ (lease a).start with uid:=6,time:=⟨2,3⟩}}
def later := {hot with time:=⟨2,4⟩}
theorem equipment :
    answer (lease hot) writer=some .shown ∧
    answer (lease (done 82 .explainHeating)) writer=some .unshown ∧
    answer (lease {hot with what:={hot.what with suitable:=false}}) writer=some .unshown ∧
    answer (second hot) writer=some .unshown ∧
    answer (second later) writer=some .unshown ∧
    answer (second {later with what:={later.what with origin:=6}}) writer=some .shown ∧
    answer (second {hot with what:={hot.what with origin:=6}}) writer=some .unshown ∧
    answer (subject 81 (.rental true true false true) [hot]) writer=some .outside ∧
    answer (subject 81 (.rental true true true false) [hot]) writer=some .outside ∧
    answer {(lease hot) with reports:=[hot,hot]} writer=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Faith.Help.Tests
