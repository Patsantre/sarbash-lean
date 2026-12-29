import Dogma.SuretyRoute
set_option autoImplicit false
namespace Dogma.Personal.Volume
open Obligations.Surety (Debt Component)
structure Claim where
  price : Nat
  interest : Nat
  clause : Nat
  provenLoss : Nat
  suitCosts : Nat
  deriving Repr, DecidableEq

def net (x : Claim) : Component → Nat
  | .principal => x.price
  | .interest => x.interest
  | .penalty => x.clause
  | .damages => x.provenLoss-x.clause
  | .courtCosts => x.suitCosts

def slice (x : Claim) (accept : Component → Bool) (c : Component) :=
  if accept c then net x c else 0
def value (x : Claim) (accept : Component → Bool) :=
  let n := slice x accept
  n .principal + n .interest + n .penalty + n .damages + n .courtCosts

def all (_ : Component) := true
def debt (c : Component) := decide (c=.principal)
def sanction (c : Component) := decide (c=.penalty ∨ c=.damages)
theorem whole (x : Claim) :
    value x all=x.price+x.interest+max x.clause x.provenLoss+x.suitCosts ∧
    value x debt=x.price ∧ value x sanction=max x.clause x.provenLoss := by
  simp [value,slice,net,all,debt,sanction];omega
theorem boundary (x : Claim) (accept : Component → Bool) :
    value x accept ≤ value x all := by
  have small (c : Component) : slice x accept c ≤ slice x all c := by
    simp [slice,all];split <;> omega
  have a := small .principal
  have b := small .interest
  have c := small .penalty
  have d := small .damages
  have e := small .courtCosts
  simp only [value];omega

def project (x : Claim) : Exposure :=
  ⟨7,0,1,x.price,⟨x.interest,⟨x.clause,x.provenLoss-x.clause⟩,true,x.suitCosts⟩,{}⟩

theorem components (x : Claim) (accept : Component → Bool) (day : Nat) :
    (project x).covered accept day []=.ok (value x accept) := by
  simp [Debt.covered,project,value,slice,net,Obligations.Surety.received,pure,bind,Except.pure,Except.bind]
  <;> rfl

structure Late where
  clause : Option Nat
  inDefault : Bool
  responsible : Bool
  deriving Repr, DecidableEq
def own (s : Late) := if s.inDefault && s.responsible then s.clause.getD 0 else 0
def gross (x : Claim) (accept : Component → Bool) (cap : Nat) (s : Late) :=
  min cap (value x accept)+own s
theorem more (x : Claim) (accept : Component → Bool) (c : Nat) (s : Late) :
    value x all < gross x accept c s ↔ s.inDefault=true ∧ s.responsible=true ∧
      ∃ n, s.clause=some n ∧ value x all-min c (value x accept)<n := by
  have le := boundary x accept
  cases h : s.clause <;> cases k : s.inDefault <;> cases e : s.responsible <;>
    simp [gross,own,h,k,e] <;> omega

def collateral (blocked : Bool) (available personal total : Nat) :=
  let real := if blocked then 0 else min available total
  (real,min personal (total-real))
theorem supplement (blocked : Bool) (a p n : Nat) :
    (collateral blocked a p n).1 + (collateral blocked a p n).2 ≤ n ∧
    (blocked=true → (collateral blocked a p n).2=min p n) := by
  cases blocked <;> simp [collateral] <;> omega

def order : Claim := ⟨100,10,20,30,5⟩
def test (c : Component → Bool) := {bank with covers:=c,totalPaymentLimit:=none,scope:=.specified 7}

theorem invoice :
    value order all=145 ∧ value order debt=100 ∧ value order sanction=30 ∧
    Promise.actual (test all) [project order] []=some 145 ∧
    Promise.actual (test debt) [project order] []=some 100 ∧
    Promise.actual (test sanction) [project order] []=some 30 ∧
    Promise.actual (test all) [project order] [⟨7,2,.interest,10,none⟩]=some 135 ∧
    gross order debt 100 ⟨some 7,true,true⟩=107 ∧
    gross order debt 100 ⟨some 7,false,true⟩=100 ∧
    gross ⟨100,0,0,0,0⟩ all 100 ⟨some 7,true,true⟩=107 ∧
    collateral true 1000 20 100=(0,20) ∧ collateral false 1000 20 100=(100,0) := by decide
end Dogma.Personal.Volume
