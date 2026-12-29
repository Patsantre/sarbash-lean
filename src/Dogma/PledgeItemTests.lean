import Dogma.PledgeItemSale
import Dogma.PledgeExpectationTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
namespace Dogma.Personal.Transfer.Collateral.Damage.Assets.Tests

def rented := Reliance.Sample.damage
def removed := {rented with facts:={rented.facts with event:=.releasedPart}}
def restored := {rented with facts:={rented.facts with now:=rented.facts.old}}
def instrument : Bill :=
  ⟨11,7,9,1,3,⟨1,3⟩,.yes,.yes,31,32,31,3,7,⟨2,1⟩,.discharge⟩
def contract (last : Moment) (p := 0) (tenant := 6) :=
  {instrument with alteration:=.rent tenant last p}
def outcome (i : Input) (u : Bill) (d := End.exclusive) :=
  (compare d u .start Lost.law i .allClaims).map fun y =>
    (y.before.toNew,y.after.toNew,y.reduction,y.payable)

theorem repair :
    Trial.summary removed=[] ∧
    removed.now.maximum=10 ∧ removed.old.maximum=10 ∧
    outcome removed instrument=[(5,2,3,2)] ∧
    outcome removed {instrument with signedByBoth:=.unknown}=[] ∧
    outcome removed {instrument with operative:=.no}=[] ∧
    outcome removed {instrument with holder:=2}=[] ∧
    outcome removed {instrument with owner:=2}=[] ∧
    outcome removed {instrument with deal:=12}=[] ∧
    outcome removed {instrument with key:=8}=[] ∧
    outcome removed {instrument with collateral:=8}=[] ∧
    outcome removed {instrument with target:=32}=[] ∧
    outcome removed {instrument with retained:=31}=[] ∧
    outcome removed {instrument with appraised:=⟨2,0⟩}=[] ∧
    outcome removed {instrument with act:=⟨1,2⟩}=[] := by
  repeat' first | apply And.intro | rfl

theorem lease :
    outcome rented {contract ⟨2,2⟩ 1 with clean:=4,other:=6}=[(5,2,3,2)] ∧
    outcome rented {contract ⟨2,2⟩ 2 with clean:=4,other:=6}=[] ∧
    outcome rented (contract ⟨2,2⟩)=[(5,2,3,2)] ∧
    outcome rented (contract ⟨2,1⟩)=[] ∧
    outcome rented (contract ⟨2,1⟩) .inclusive=[(5,2,3,2)] ∧
    outcome restored (contract ⟨2,1⟩)=[(5,5,0,5)] ∧
    outcome restored (contract ⟨2,0⟩) .inclusive=[(5,5,0,5)] ∧
    outcome restored (contract ⟨2,2⟩ 3)=[(5,5,0,5)] ∧
    outcome rented (contract ⟨2,2⟩ 0 3)=[] ∧
    outcome restored (contract ⟨1,3⟩)=[] ∧
    outcome removed (contract ⟨2,2⟩)=[] ∧
    outcome rented instrument=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Collateral.Damage.Assets.Tests
