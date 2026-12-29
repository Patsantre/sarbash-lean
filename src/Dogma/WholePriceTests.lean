import Dogma.WholePrice
import Dogma.BatchValueTests
set_option autoImplicit false
namespace Dogma.Exchange.Batch.Equivalent.Tests
open Trials

def specialOrder := {item with sequence:=.afterAll}
def under (o : Order) (t : Moment) (n : Nat) :=
  sue .accepted o {} logBook t {} (priceClaim o n) none

theorem lastGoods :
    totals specialOrder logBook cut=some ⟨40,31⟩ ∧
    under item cut 89=some .pass ∧
    under specialOrder cut 89=some .early ∧
    view .author .suspend specialOrder logBook cut=some (.deferred 269) ∧
    under specialOrder ⟨3,0⟩ 1=some .early ∧
    totals specialOrder logBook ⟨3,1⟩=some ⟨100,31⟩ ∧
    under specialOrder ⟨3,1⟩ 269=some .pass ∧
    under specialOrder ⟨3,1⟩ 270=some .amount ∧
    under {specialOrder with due:=⟨3,1⟩} ⟨3,1⟩ 269=some .early ∧
    under {specialOrder with due:=⟨3,1⟩} ⟨3,2⟩ 269=some .pass ∧
    view .author .suspend specialOrder logBook ⟨3,1⟩=some (.fixed 0) := by
  repeat' first | apply And.intro | rfl

end Dogma.Exchange.Batch.Equivalent.Tests
