import Dogma.ChoiceEntire
import Dogma.ChoiceTogetherTests
import Dogma.MixedBanTests

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
namespace Dogma.Alternative.Entire.Tests
open Abstain
section
open Together.Tests
theorem firstEvent :
    selection aligned due d [same] (.strict .first)=some first ∧
    resolution aligned due d [same] (.strict .first)=paid ∧
    resolution aligned due d [same] (.commonEnd due)=paid ∧
    selection (interval t0) due d [same] (.strict .first)=some first ∧
    resolution (interval t0) due d [same] (.strict .first)=none ∧
    selection aligned due d [say bb t0] (.strict .first)=none ∧
    resolution aligned due d [say bb t0] (.strict .first)=none ∧
    witnesses aligned due d [same] (.strict .first)=
      [(.regular same,.restraint .completed),(.silent t0 ba,.restraint .completed)] ∧
    selection file Together.Tests.stop expr [words] (.strict .first)=some ⟨start,11,ba⟩ ∧
    resolution file Together.Tests.stop expr [words] (.strict .first)=paid := by
  repeat' first | apply And.intro | rfl
end
section
open MixedBan.Tests
theorem fullInterval :
    selection log finish third [] old=none ∧
    resolution log finish third [] old=free ∧
    selection log finish third [] extended=some ⟨finish,11,ban⟩ ∧
    resolution log finish third [] extended=done ∧
    selection log finish third [part turn] extended=none ∧
    resolution log finish third [part turn] extended=free ∧
    selection log finish firstPart [part turn] extended=some ⟨turn,11,money⟩ ∧
    resolution log finish firstPart [part turn] extended=
      some (.decided (.claim {owes third.a money with units:=60})) ∧
    selection onlyWords finish third [] extended=none ∧
    resolution onlyWords finish third [] extended=none ∧
    selection (spanning due) finish third [] extended=none ∧
    resolution (spanning due) finish third [] extended=free := by
  repeat' first | apply And.intro | rfl

theorem twoDifferentGrounds :
    selection log later third [after] old=some ⟨later,11,money⟩ ∧
    selection log later third [after] extended=some ⟨finish,11,ban⟩ ∧
    resolution log later third [after] old=done ∧
    resolution log later third [after] extended=done ∧
    witnesses log later third [after] extended=[(.silent finish ban,.restraint .completed)] ∧
    witnesses log later third [after] old ≠ witnesses log later third [after] extended := by
  repeat' first | apply And.intro | rfl | decide
end

end Dogma.Alternative.Entire.Tests
