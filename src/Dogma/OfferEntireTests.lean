import Dogma.OfferEntireDecision
import Dogma.BeforeOrderTests
set_option autoImplicit false
namespace Dogma.Foreign.PartialDefence.Before.Entire.Examples
open Actor PersonalOffer
open Before.Tests (onOrder onRisk order risk book extra reaction plus ask)
def requireWhole (t : Tender) (c := Choice.decline) : File :=
  {t := {t with allTogether := true,partRules := []},
   cut := ⟨5,3⟩,answers := [reaction c]}
def now := book order ⟨5,3⟩
def whole := requireWhole onOrder
def claimsAt (a : Ledger) (f : File) (v := Reading.listed) :=
  (Entire.read v a (some f)).map fun z => (z.demands,z.receipt)
def hundred : List Demand := [ask 10 100]
def denied : Option (Result × Account) :=
  some (⟨some .decline,some true,some (ask 10 100)⟩,⟨0,100,0⟩)
def took : Option (Result × Account) :=
  some (⟨some .accept,none,some (ask 10 59)⟩,⟨41,59,0⟩)

theorem refuses (v : Reading) :
    Before.read v now (some whole) = none ∧
    claimsAt (book order) whole v = some (hundred,none) ∧
    claimsAt (book order ⟨5,1⟩) whole v =
      some (hundred,some (⟨none,none,some (ask 10 100)⟩,⟨0,100,0⟩)) ∧
    claimsAt now whole v = some (hundred,denied) ∧
    claimsAt (book risk ⟨5,3⟩) (requireWhole onRisk) v = some (hundred,denied) ∧
    claimsAt now (requireWhole onOrder .accept) v = some ([ask 10 59],took) ∧
    claimsAt (extra now) (plus whole) v = some ([ask 10 100,ask 30 41],denied) ∧
    claimsAt (extra now) (plus (requireWhole onOrder .accept)) v =
      some ([ask 10 59,ask 30 41],took) := by
  cases v <;> repeat' first | apply And.intro | rfl

theorem separateQuestions :
    let clash := {whole with t := {onOrder with allTogether := true}}
    objection clash.t = .clash ∧
    claimsAt now clash =
      some (hundred,some (⟨some .decline,none,some (ask 10 100)⟩,⟨0,100,0⟩)) ∧
    claimsAt now (plus whole) = none ∧
    claimsAt now {whole with answers := [reaction .decline,reaction .accept]} = none ∧
    claimsAt now {whole with t := {whole.t with divisible := false}} = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.PartialDefence.Before.Entire.Examples
