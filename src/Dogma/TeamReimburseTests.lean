import Dogma.TeamReimburse
import Dogma.TeamCashTests
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 10000
namespace Dogma.Personal.Team.Book.Account.Refund.Test
open Cases Account.Tests

def form := {three with limited:=false}
def transfer (i giver n : Nat) (target := 2) : Line :=
  ⟨200+i,11,⟨5,i⟩,⟨giver,⟨7,giver,target,.money 1,n⟩,true⟩⟩
def initial := [line 1 2 2 10,line 2 2 3 20,line 3 2 4 40]
def weight (p : Person) := if p=2 then 1 else if p=3 then 2 else 4
def mix : Case :=
  ⟨form,signed form,⟨4,0⟩,⟨4,3⟩,⟨5,5⟩,2,initial,[transfer 1 3 8],weight⟩
def fromList (ys : List Line) (ask := 3) := portionOf {mix with returns:=ys} ask
def thirds :=
  let f := {form with header:={form.header with debt:=loan 7 100}, parts:=[⟨2,10⟩,⟨3,20⟩,⟨4,70⟩]}
  {mix with form:=f, signatures:=signed f, weight:=(fun _ => 1), bank:=[line 1 2 2 10,line 2 2 3 20,line 3 2 4 70],returns:=[]}

theorem threeKinds :
    portionOf mix 2=some (70,0,7) ∧ portionOf mix 3=some (0,84,7) ∧
    portionOf mix 4=some (0,280,7) ∧
    fromList []=some (0,140,7) ∧ fromList [transfer 1 3 8,transfer 2 3 12]=some (0,0,7) ∧
    fromList [transfer 1 3 8,transfer 2 3 13]=none ∧
    fromList [transfer 1 3 8 4]=none ∧ fromList [transfer 1 3 8 1]=none ∧
    fromList [transfer 1 3 8,transfer 1 3 8]=none ∧
    fromList [{transfer 1 3 8 with uid:=102}]=none ∧
    fromList [{transfer 1 3 8 with time:=⟨4,3⟩}]=none ∧
    portionOf {mix with bank:=[line 1 2 2 10,line 2 2 3 20,line 3 2 4 39]} 3=none ∧
    portionOf {mix with bank:=[line 1 2 2 10,line 2 2 3 20,line 3 3 4 40]} 3=none ∧
    portionOf mix 1=none ∧ portionOf mix 0=none := by
  repeat' first | apply And.intro | rfl

theorem thirdsExact :
    portionOf thirds 2=some (100,0,3) ∧ portionOf thirds 3=some (0,100,3) ∧
    portionOf {thirds with returns:=[transfer 1 3 33]} 3=some (0,1,3) ∧
    portionOf {thirds with returns:=[transfer 1 3 34]} 3=none ∧
    (∀ n : Nat, n*3≠100) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro n; omega

end Dogma.Personal.Team.Book.Account.Refund.Test
