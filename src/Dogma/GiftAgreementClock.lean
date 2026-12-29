import Dogma.GiftAgreementTests

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
namespace Dogma.GiftAgreement.Tests

def opposed (whenSaid whenKnown : Moment) :=
  {no with expressed:=whenSaid,proved:=whenKnown}
def later (p : Paper) :=
  {file [yes,p] with request:={base 51 with cut:=⟨5,2⟩}}

theorem changedMinute :
    status (file [yes,opposed ⟨5,1⟩ ⟨5,1⟩]) = (.response .conflict,some 0,none) ∧
    status (file [yes,opposed ⟨5,1⟩ ⟨5,2⟩]) = status (file [yes]) ∧
    status (later (opposed ⟨5,1⟩ ⟨5,2⟩)) = (.response .conflict,some 0,none) ∧
    status (later (opposed ⟨5,2⟩ ⟨5,2⟩)) = status (file [yes]) ∧
    status (later {no with terms:={act.terms with payment:={act.terms.payment with uid:=52}}})
      = status (file [yes]) ∧
    ((evaluate (later (opposed ⟨5,1⟩ ⟨5,2⟩))).bank.map
      fun x => x.after.history.map Item.uid) = some [51] := by
  repeat' first | apply And.intro | rfl

end Dogma.GiftAgreement.Tests
