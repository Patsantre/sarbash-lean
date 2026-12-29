import Dogma.RiskIncrease
set_option autoImplicit false
namespace Dogma.Indemnify.Increase.Trials
open Indemnify.Trials

def charge : Contribution := ⟨2,12,some .deliberate,true,20000,false,⟨day 18,.yes⟩⟩
def reduction (n : Nat) : Decision := ⟨31,12,7,80000,n,day 20⟩
def file (i b j : Nat) : File :=
  ⟨court,Indemnify.Trials.event court,i==1,some (day 19),{charge with degree:=if b=1 then some .deliberate else some .simple},
  if j=0 then none else some (reduction j)⟩

def outcome (v c) (n := 0) :=
  review v {file 1 1 65000 with testimony:=c} 80000 n (day 30)
def late := {charge with finding:=⟨day 21,.yes⟩}
def openCase := {file 1 1 0 with testimony:=late}

def result (a p : Nat) : Outcome → List Nat
  | .confirmed n => [a,n,n-p,0]
  | .waiting => [a,0,0,1]
  | .clash => [a,0,0,2]
def trial (s i b j : Nat) := do
  let f := file i b j
  let a ← claim {window with seen:=day s} f.terms f.matter bundle
  return result a (paid f.terms) (review .claimant f a 0 (day s))

theorem order :
    lower .causal 70 100 20=70 ∧ lower .difference 70 100 20=50 ∧
    lower .noFormula 70 100 20=0 ∧
    outcome .claimant charge=.confirmed 65000 ∧
    outcome .claimant {charge with actor:=1}=.clash ∧
    outcome .anyParty {charge with actor:=1}=.confirmed 65000 ∧
    outcome .anyParty {charge with actor:=3}=.clash ∧
    outcome .claimant {charge with degree:=some .gross}=.clash ∧
    outcome .claimant {charge with triggered:=true,amount:=0}=.clash ∧
    outcome .claimant {charge with cause:=false}=.clash ∧
    outcome .claimant late=.clash ∧ outcome .claimant charge 66000=.clash ∧
    review .claimant openCase 80000 0 (day 18)=.waiting ∧
    review .claimant openCase 80000 0 (day 30)=.confirmed 80000 ∧
    insurance true true true .deliberate 20 100=20 ∧
    insurance false true true .deliberate 20 100=0 ∧
    insurance true true true .gross 20 100=0 := by decide



def taxFile (hasDocument submitted deliberate : Bool) (causal : Nat) : File :=
  let c := {charge with cause:=hasDocument && !submitted,amount:=causal,
                         degree:=if deliberate then some .deliberate else some .simple}
  ⟨tax,Indemnify.Trials.event tax,true,some (day 19),c,some ⟨31,12,7,60,45,day 20⟩⟩
def custom (a b d k) := review .claimant (taxFile a b d k) 60 (60-k) (day 30)

theorem taxProof :
    custom true false true 15=.confirmed 45 ∧ custom true false true 14=.clash ∧
    custom true false false 15=.clash ∧ custom false false true 15=.clash ∧
    custom true true true 15=.clash := by decide

theorem archived :
    trial 19 0 1 65000=some [80000,80000,55000,0] ∧
    trial 20 0 1 65000=some [80000,0,0,2] ∧
    trial 20 1 0 65000=some [80000,0,0,2] ∧
    trial 20 1 0 80000=some [80000,80000,55000,0] ∧
    trial 19 1 1 65000=some [80000,0,0,1] ∧
    trial 20 1 1 0=some [80000,0,0,1] ∧
    trial 20 1 1 65000=some [80000,65000,40000,0] ∧
    trial 20 1 1 80000=some [80000,80000,55000,0] := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Increase.Trials
