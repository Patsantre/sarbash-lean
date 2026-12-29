import Dogma.TeamPriority
import Dogma.TeamCashTests
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 15000
namespace Dogma.Personal.Team.Book.Account.Priority.Tests
open Cases
def all : Agreement := ⟨{three with limited:=false},[2,4],3,.all⟩
def anyOne := {all with rule:=.any}
def signedBy (a : Agreement) (i : Person) : Assent := ⟨i,11,⟨1,i⟩,(i,a)⟩
def file (a : Agreement) (xs : List Letter) : File :=
  ⟨a,[1,2,3,4].map (signedBy a),⟨4,0⟩,xs,[],.regular,.notRequested,0⟩
def ask (i p : Nat) (a := all) (who := 1) (handed := true) : Letter :=
  ⟨300+p,11,⟨4,p⟩,⟨a,who,i,handed⟩⟩
def demand (f : File) := answer f (ask 3 5 f.a) Allocation.single
def both := file all [ask 2 1,ask 4 3]
theorem specified :
    demand (file all [])=some 0 ∧ demand (file all [ask 4 2])=some 0 ∧
    demand (file anyOne [ask 4 2 anyOne])=some 70 ∧
    demand (file anyOne [ask 4 2])=some 0 ∧
    demand both=some 70 ∧ demand (file all [ask 4 1,ask 2 2])=some 70 ∧
    demand (file all [ask 2 1,ask 4 7])=some 0 ∧
    demand (file all [ask 2 1,{ask 4 5 with uid:=310}])=none ∧
    demand (file all [ask 2 1,ask 4 3 all 1 false])=some 0 ∧
    demand (file all [ask 2 1,ask 4 3 all 8])=some 0 ∧
    demand (file all [ask 2 1,ask 7 3])=some 0 ∧
    demand (file all [ask 2 1,ask 2 3])=some 0 := by
  repeat' first | apply And.intro | rfl

theorem recorded :
    demand {both with signs:=[signedBy all 1,signedBy all 2,signedBy anyOne 3,signedBy all 4]}=none ∧
    demand {both with signs:=[signedBy all 1,signedBy all 2,signedBy all 4]}=none ∧
    demand (file {all with front:=[]} [])=none ∧
    demand (file {all with front:=[2,3,4]} [])=none ∧
    demand (file all [ask 2 1,ask 4 3,ask 4 3])=none ∧
    demand (file all [ask 4 3,ask 2 1])=none ∧
    answer both (ask 4 5) Allocation.single=none ∧
    answer both (ask 3 5 all 1 false) Allocation.single=none ∧
    answer both (ask 3 5 all 9) Allocation.single=none ∧
    answer both {ask 3 5 with uid:=1} Allocation.single=none := by
  repeat' first | apply And.intro | rfl

def part := Account.Tests.line 2 2 2 10
def partialCase := {both with bank:=[part]}
theorem recovery :
    demand partialCase=some 60 ∧
    demand {both with bank:=[Account.Tests.line 2 2 2 10 false]}=some 70 ∧
    demand {both with bank:=[Account.Tests.line 6 2 2 10]}=some 70 ∧
    demand {both with bank:=[Account.Tests.line 3 2 2 10]}=none ∧
    demand {both with bank:=[{part with uid:=301}]}=none ∧
    demand {partialCase with route:=.pact}=some 0 ∧
    demand {partialCase with route:=.pact,reply:=.refused,direct:=12}=some 48 ∧
    demand {partialCase with route:=.statute,reply:=.reasonableTimeExpired,direct:=60}=some 0 := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Team.Book.Account.Priority.Tests
