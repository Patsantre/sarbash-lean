import Dogma.InternalAgreementTests
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Plural.ShareBack.Contract.Tests
open Passive.Trials (act)
open Trials (paid)
def furniture := act 4 (.paid 11 10 (.thing 7) 1)
def service := act 5 (.paid 12 10 (.service 8) 1)
def due (es : List Passive.Step) (endAt := Moment.mk 2 5) :=
  read beforePay (allThree beforePay) endAt (paid++es)

theorem anyObject :
    due []=some (.duties [(11,.give 7),(12,.serve 8)]) ∧
    due [furniture]=none ∧ due [service]=none ∧ due [furniture,service]=none ∧
    due [service] ⟨2,4⟩=due [] ∧
    due [{furniture with deal:=18}]=due [] ∧
    due [{furniture with what:={furniture.what with which:=8}}]=due [] ∧
    due [act 4 (.paid 11 10 (.thing 20) 1)]=none ∧
    due [act 4 (.paid 11 20 (.thing 7) 1)]=due [] ∧
    due [act 4 (.paid 11 10 (.thing 7) 0)]=due [] ∧
    adjust (Pair.payments 40 60++[act 3 (.paid 10 11 (.work 7) 1)])=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.ShareBack.Contract.Tests
