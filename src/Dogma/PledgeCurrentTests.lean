import Dogma.EstatePrincipalTests
import Dogma.PledgeFourthParty
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Dogma.Personal.Transfer.Collateral.Damage.Trial

open Inheritance.File Denial Current
def heirs : Data :=
  {Tests.base with death:={Tests.base.death with happened:=⟨1,4⟩},accepted:={Tests.base.accepted with date:=⟨1,5⟩,known:=⟨1,6⟩},known:=⟨5,0⟩,paid:=[]}
def currentOffer (p : Person) (n := 10) (time := Moment.mk 2 1) : Input :=
  {active (fourth 3) (fun _ => true) with facts:=all.facts,offer:=(requestAt n p time ⟨2,2⟩).offer}
def upTo (p : Person) (n := 10) (s := Size.whole) (e := heirs) (c := Moment.mk 2 2) :=
  inheritance (currentOffer p n) e .atRefusal s c

def small := {heirs with accepted:={heirs.accepted with value:=3,consumed:=0}}
def given := some (Promise.Suit.mk 1 2 100 7 (.money 1) 5)
def resultAfter (p n : Nat) (s := Size.whole) := (upTo p n s).bind Status.claim
theorem substitution :
    Decision (currentOffer 4) .atRefusal .whole=.ok none ∧
    Decision (currentOffer 0) .atRefusal .whole=.ok (some .declinedAll) ∧
    (upTo 4).map (·.title.debtor)=some 4 ∧
    (upTo 4).bind (·.why)=some .declinedAll ∧
    (upTo 0).bind (·.why)=none ∧
    (upTo 2).bind (·.why)=some .declinedAll ∧
    resultAfter 2 10=none ∧ resultAfter 4 10=none ∧
    resultAfter 0 10=given ∧ resultAfter 8 10=given ∧
    resultAfter 4 5 .alsoLiability=given ∧ resultAfter 2 5=given ∧
    resultAfter 2 5 .alsoLiability=none ∧
    (upTo 2 5 .alsoLiability).bind (·.why)=some .declinedOwn := by
  repeat' first | apply And.intro | rfl

theorem onEstate :
    (upTo 4 10 .whole small).map (·.collectible)=some 3 ∧
    (upTo 4 10 .whole small).map (·.title.units)=some 10 ∧
    (upTo 4 10 .whole small).bind (·.beforeRefusal)=given ∧
    (upTo 4 10 .whole small).bind Status.claim=none ∧
    (upTo 4 3 .alsoLiability small).bind Status.claim=given ∧
    (upTo 4 10 .whole heirs ⟨2,1⟩).bind Status.claim=given ∧
    upTo 4 10 .whole {heirs with accepted:={heirs.accepted with accepted:=false}}=none ∧
    upTo 4 10 .whole {heirs with accepted:={heirs.accepted with heir:=1}}=none ∧
    upTo 4 10 .whole {heirs with accepted:={heirs.accepted with heir:=2}}=none ∧
    upTo 4 10 .whole {heirs with nature:={heirs.nature with debtor:={heirs.nature.debtor with personal:=true}}}=none ∧
    inheritance (currentOffer 4 10 ⟨1,4⟩) heirs .atRefusal .whole ⟨2,2⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Collateral.Damage.Trial
