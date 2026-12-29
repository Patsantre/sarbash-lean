import Dogma.LoanLate

set_option autoImplicit false
namespace Dogma.Bilateral.History.Late.Tests
open Trial

def agreement : Conditions := ⟨primary,⟨1,3⟩,some true,some true⟩
def instalment : Item Delivery := pay 2 40 2
def snapshot (t : Nat) : Book := ⟨start,[instalment],⟨1,t⟩⟩
def later := snapshot 4

theorem expiry :
    further agreement ⟨start,[],⟨1,1⟩⟩=some (80,some true,some false) ∧
    further agreement (snapshot 3)=some (40,some true,some false) ∧
    further agreement later=some (40,some true,some true) ∧
    further {agreement with liability:=none} later=some (40,some true,none) ∧
    further {agreement with liability:=some false} later=some (40,some true,some false) ∧
    further {agreement with fee:=some false} later=some (40,some false,some true) ∧
    further agreement {later with paid:=[instalment,pay 3 40 4]}=some (0,some false,some false) := by
  repeat' first | apply And.intro | rfl

theorem attribution :
    further agreement {later with paid:=[{instalment with what:={instalment.what with recipient:=21}}]}=none ∧
    further agreement {later with paid:=[instalment,pay 2 40 4]}=none ∧
    further agreement {later with paid:=[instalment,pay 3 41 4]}=none ∧
    further agreement {later with paid:=[instalment,pay 3 40 5]}=none ∧
    further {agreement with loan:={primary with source:=5}} later=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Bilateral.History.Late.Tests
