import Dogma.RiskRecovery
import Dogma.RiskSaleDocumentTests
import Dogma.RiskCompanyVoteTests
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 27000
namespace Dogma.Indemnify.Recovery.Tests
open Indemnify.Trials (day loss window remit)
open Sale.Tests (suit fees)
open Sale.Document.Tests (deed)
def received := remit 2 1
def other (k p n : Nat) : Item Delivery := ⟨81,45,day 10,⟨k,9,p,.money 1,n⟩⟩
def ballot := {Indemnify.Trials.vote with rate:=.fixed 2}
def f : Ballots.Vote.File := {Ballots.Vote.Tests.individual with
  agreement:=ballot,expense:={loss ballot 17 2 with restored:=2}}
def compare (b : Basis) (z := f) (xs := [other 17 2 2]) :=
  vote z .both .included b ⟨.yes,xs⟩
theorem fixed :
    Ballots.result window ballot f.issue [f.expense] f.ballot=some 2 ∧
    Ballots.Vote.issue f .both .included=.owed 0 0 0 0 ∧
    compare .occurrence=some (.owed 2 0 2 0) ∧
    compare .afterReturns=some (.owed 0 0 0 0) ∧
    compare .afterReturns f []=none ∧
    compare .afterReturns {f with payments:=[received]}=some (.owed 0 1 0 1) ∧
    compare .occurrence {f with payments:=[received]}=some (.owed 2 1 1 0) ∧
    compare .occurrence {f with payments:=[received]} [{other 17 2 2 with uid:=15}]=none := by
  repeat' first | apply And.intro | rfl
def stock (u : Nat) := {suit with loss:={loss fees 21 2 with restored:=u}}
def check (u : Nat) (xs : List (Item Delivery)) :=
  sale deed window (stock u) none (some (Survival.judgment .invalid))
    Survival.standard [received] ⟨.yes,xs⟩
def payback := other 21 3 1
theorem twice :
    check 0 []=some (1,[(.invalid,some ⟨2,1,1,0⟩)]) ∧
    check 1 [payback]=some (1,[(.invalid,some ⟨1,1,0,0⟩)]) ∧
    check 1 []=none ∧ check 1 [received]=none ∧
    check 1 [{payback with uid:=received.uid}]=none ∧
    check 1 [{payback with time:=received.time}]=none ∧
    check 1 [other 21 2 1]=none ∧ check 1 [other 17 3 1]=none ∧
    check 1 [other 21 3 2]=none ∧ check 2 [payback,payback]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Recovery.Tests
