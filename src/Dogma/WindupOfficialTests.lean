import Dogma.WindupOfficialProof
import Dogma.WindupPortionLawTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Dogma.Windup.Portions.Official.Tests
open Portions.Trials (firstPaid start post note)
open Cession
def changeTo (f : File) (g : Basis) := {f with sale:={f.sale with cause:=g}}
def sold (f : File) (n:=4) (b:=false) (e:=true) (ok:=true) :=
  changeTo f (.auction ⟨e,b⟩ f.sale.move ok n)
def byCourt (f : File) (person:=6) (allowed:=true) :=
  changeTo f (.court allowed true person f.sale.move.key)
def amount (f : File) := (evaluate f).map fun xs =>
  xs.map fun r => (received f r,extinguished r,keptAlive r,unused f r)

theorem fromSeven :
    Law.evaluate (sold firstPaid)=none ∧
    amount (sold firstPaid)=some [(3,3,4,0)] ∧
    amount (sold firstPaid 4 true false)=some [(3,3,4,0)] ∧
    amount (sold firstPaid)=amount (Law.Tests.transfer firstPaid) ∧
    amount (sold firstPaid)=amount firstPaid ∧
    amount (sold firstPaid 7)=some [(3,0,7,0)] ∧
    amount (sold firstPaid 8)=none ∧ amount (sold firstPaid 0)=none ∧
    amount (byCourt firstPaid)=some [(3,0,7,0)] ∧
    amount (byCourt firstPaid 7)=none ∧ amount (byCourt firstPaid 6 false)=none := by
  repeat' first | apply And.intro | rfl

def wrong := changeTo firstPaid (.auction ⟨true,false⟩ {firstPaid.sale.move with next:=7} true 4)
def late := {firstPaid with sale:={firstPaid.sale with
  move:={firstPaid.sale.move with date:=firstPaid.first.entry.when}}}
theorem rejects :
    amount wrong=none ∧ amount (sold late)=none ∧
    amount (sold firstPaid 4 false false)=none ∧
    amount (sold firstPaid 4 false true false)=none ∧
    amount (sold {firstPaid with allowed:=false})=none ∧
    amount (sold {firstPaid with residual:=.unknown})=none ∧
    amount (sold {firstPaid with sale:=start.sale})=none := by
  repeat' first | apply And.intro | rfl

theorem address :
    amount (sold (Portions.Trials.post 3 (some 3) [note 1]))=some [(0,6,4,3)] ∧
    amount (sold (Portions.Trials.post 3 (some 3) [note 2]))=none ∧
    amount (sold (Portions.Trials.post 3 (some 3) [note 3]))=some [(3,6,1,0)] ∧
    amount (sold (Portions.Trials.post 3 none []))=
      some [(3,6,1,0),(3,5,2,0),(3,4,3,0),(3,3,4,0)] ∧
    amount (sold (Portions.Trials.post 6 (some 3) [note 1]))=some [(3,6,1,0)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Portions.Official.Tests
