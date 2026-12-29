import Dogma.MixedProhibited
import Dogma.MixedCertainTests
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace Dogma.Redress.Shared.Division.Basis.Negative
open Injury.Restraint
open Division.Tests (q shared quarter law contract special issue later)
open Shared.Trials (context)
open Fault.Trials (day)

def restriction : Terms := ⟨7,4,2,3,18,1,.sale,day 1,day 9,.yes⟩
def acts : Lot := ⟨2,9,10,1,true,true,.yes,.yes,day 4,day 8,day 4,.yes⟩
def event := Injury.Restraint.incident restriction acts
def assign (x : Hearing) (i:=event) :=
  {x with file:={x.file with breach:=i},assessment:={x.assessment with breach:=i,lot:=some (.holder,restriction,acts)}}
def claim (x : Hearing) (c : Cut) (power:=shared) (lot:=acts) :=
  Basis.order .holder restriction lot .finding context (assign x) power quarter c (day 8) []
def combined := assign q
def incorrect := assign q {event with kind:=.missing}
def growth := Division.Tests.issue {Division.Tests.later with reasonable:=false} .yes .no
def riskAt (a : Fault.Basis) (n : Nat) :=
  claim (special a growth) ⟨0,n,0,0,0⟩ ⟨.neither,true,false⟩

theorem shares :
    Injury.Restraint.verdict .holder restriction acts (day 7) (day 7)=.yes ∧
    (Fault.award .business .text combined.file combined.hearing combined.loss).map Bond.units=some 8 ∧
    claim q (only 2)=some ⟨2,6,0⟩ ∧ claim q (only 3)=none ∧
    claim law (only 2)=some ⟨2,6,0⟩ ∧ claim contract (only 2)=some ⟨2,6,0⟩ ∧
    settle .finding context incorrect shared quarter (only 2) (day 8) []=none ∧
    hear context incorrect=[] ∧
    claim q (only 2) shared {acts with distribution:=false}=none ∧
    claim q (only 2) shared {acts with established:=.unknown}=none ∧
    claim q (only 2) shared {acts with start:=day 5}=none ∧
    alone context combined openLimits Division.Tests.one shared=[1,2,3,4,5,6,7] ∧
    riskAt (.statute 8 .risk) 0=some ⟨0,8,0⟩ ∧
    riskAt (.statute 8 .risk) 3=some ⟨3,5,0⟩ ∧
    riskAt (.pact 9 .risk) 0=some ⟨0,8,0⟩ ∧
    riskAt (.pact 9 .risk) 3=some ⟨3,5,0⟩ := by
  repeat' first | apply And.intro | rfl

def other := {acts with holder:=41}
def relink (x : Hearing) (b : Lot) :=
  {x with assessment:={x.assessment with lot:=some (.holder,restriction,b)}}

theorem notInterchangeable :
    Injury.Restraint.incident restriction acts=Injury.Restraint.incident restriction other ∧
    Injury.Restraint.verdict .holder restriction other (day 6) (day 6)=.yes ∧
    claim q (only 2) shared other=none ∧
    claim q (only 2) shared {acts with maker:=31}=none ∧
    claim q (only 2) shared {acts with known:=day 7}=none ∧
    order .holder restriction other .finding context (relink combined other) shared quarter (only 2) (day 8) []=some ⟨2,6,0⟩ ∧
    order .holder restriction acts .finding context (relink combined other) shared quarter (only 2) (day 8) []=none ∧
    order .holder restriction acts .finding context {combined with assessment:={combined.assessment with lot:=none}}
      shared quarter (only 2) (day 8) []=none ∧
    order .maker restriction acts .finding context combined shared quarter (only 2) (day 8) []=none := by
  repeat' first | apply And.intro | rfl

def afterCash (b : Lot) (x := combined) :=
  order .holder restriction b .finding context x shared ⟨some ⟨3,8⟩,none⟩
    (only 3) (day 8) [Money.Tests.paid]

theorem exactParty :
    afterCash acts=some ⟨3,1,0⟩ ∧ afterCash other=none ∧
    afterCash other (relink combined other)=some ⟨3,1,0⟩ ∧
    afterCash acts (relink combined other)=none ∧
    afterCash {acts with known:=day 7} (relink combined {acts with known:=day 7})=none ∧
    afterCash acts (assign law)=some ⟨3,1,0⟩ ∧ afterCash other (assign law)=none ∧
    afterCash acts (assign contract)=some ⟨3,1,0⟩ ∧ afterCash other (assign contract)=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Shared.Division.Basis.Negative
