import Dogma.RecoveryReverse
import Dogma.RecoveryCourtTests
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace Dogma.Redress.Release.Worth.Retention.Tests
open Worth.Tests (c claim art book price back fine repay)
open Sign.Tests (pos)
open Exchange.Batch (Entries)

def same := art {book with promised:=100,extra:=100}
def returnedPrice := [price,back 100,fine 3 7]
def answersAt (f : Case) (xs : Entries) (a := Reading.both) (p := Evidence.unknown) :=
  (paths f xs (pos 9) a .distinct p).map fun w =>
    (w.net,w.account.covered,w.account.canAsk,w.may)

theorem zero :
    claim same returnedPrice .both=some (0,(0,0),[(true,false)]) ∧
    claim same returnedPrice .economic=some (0,(0,0),[(false,true)]) ∧
    claim same returnedPrice .paymentOfEach=some (0,(0,0),[(false,true)]) ∧
    claim same [price,back 100,fine 2 7] .both=some (0,(1,0),[(false,true)]) ∧
    claim same [price,back 99,fine 3 7] .both=some (0,(0,1),[(false,true)]) ∧
    claim same [price,back 99,repay 1,fine 3 7] .both=some (1,(0,0),[(true,false)]) ∧
    claim same [price,back 99,repay 1,fine 3 7] .economic=some (1,(0,0),[(true,false)]) := by
  repeat' first | apply And.intro | rfl

def less := [price,back 100,repay 5]
def choices := [(false,false,true,true),(true,false,true,false)]
theorem net :
    answersAt c less=choices ∧ answersAt c less .economic=choices ∧
    answersAt c [price,back 1,repay 5]=choices ∧
    answersAt c less .economic .yes=[(true,false,true,false)] ∧
    answersAt c less .economic .no=[(false,false,true,true)] ∧
    answersAt c less .economic .conflict=[] ∧
    answersAt c [price,repay 5]=[(false,false,true,true),(true,false,true,true)] ∧
    answersAt c [price,back 100,repay 6] .economic=
      [(false,true,false,false),(true,true,false,false)] ∧
    answersAt {c with bars:=[.law]} less=
      [(false,false,false,false),(true,false,false,false)] ∧
    answersAt same returnedPrice .economic=choices ∧
    answersAt same returnedPrice .both=[(false,true,false,false),(true,true,false,false)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Worth.Retention.Tests
