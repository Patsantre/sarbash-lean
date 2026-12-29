import Dogma.GuaranteeCost
import Dogma.GuaranteeAccordTests
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

namespace Dogma.Guarantee.Cost.Trials
open Guarantee.End.Accord (Case assess)
open Guarantee.End.Accord.Trials (initial)

def usual : Pact := ⟨5,2,3,2,.silent⟩
def coveredByBank := {usual with term:=.insurance}
def e := Ledger.money 1 12 1 8 50
def r := Ledger.money 2 12 2 8 30
def book : Case := {initial true with history:=[e,r]}

theorem stake :
    claim book usual 1=some 80 ∧
    claim book {usual with price:=0} 1=some 80 ∧
    claim book {usual with term:=.credit} 1=some 80 ∧
    claim book coveredByBank 1=some 0 ∧
    claim book {coveredByBank with price:=0} 1=some 0 ∧
    assess .term book=some false ∧
    claim {book with cut:=⟨12,1⟩} usual 1=some 50 ∧
    claim {book with cut:=⟨11,3⟩} usual 1=some 0 := by
  repeat' first | apply And.intro | rfl

theorem participants :
    claim book {usual with id:=4} 1=none ∧
    claim book {usual with bank:=1} 1=none ∧
    claim book {usual with obligor:=1} 1=none ∧
    claim book usual 2=none ∧
    claim {book with history:=[e,e]} usual 1=none ∧
    claim {book with history:=[e,{r with what:={r.what with call:=17}}]} usual 1=none ∧
    claim {book with history:=[e,{r with what:={r.what with received:=false}}]} usual 1=some 50 ∧
    claim {book with history:=[e,{r with what:={r.what with asset:=.money 2}}]} usual 1=some 50 ∧
    claim {book with history:=[e,{r with what:={r.what with beneficiary:=2}}]} usual 1=some 50 := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Cost.Trials
