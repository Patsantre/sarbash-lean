import Dogma.CessionFeeTests
set_option autoImplicit false
namespace Dogma.Cession.Cost.Archive
open Obligations.ClaimTransfer Cession.Archive Cession.Trials Cost.Trials

def receipt (key day byParty q : Nat) : Obligations.ClaimTransfer.Entry Key (CostEvent Key Person) :=
  ⟨m.id,key,clock ⟨day,2⟩,.reimbursed byParty 2 1 q⟩
def spent (key day a o : Nat) : Obligations.ClaimTransfer.Entry Key (CostEvent Key Person) :=
  ⟨m.id,key,clock ⟨day,1⟩,.incurred 2 1 a o true true⟩

def previous (mode citizen actual old buyer : Nat) :=
  let c : Costs Key Person :=
    {currency:=1,debtorIsIndividual:=citizen==1,applyPlenum18:=mode==1,
     entries:=[receipt 40 3 3 old,receipt 41 4 6 buyer,spent 42 6 80 20,spent 43 7 actual 40]}
  let f := Mail.Archive.ledger 100 [] []
  c.atTime {f with scope:={principal:=.amount 40}} (clock ⟨10,0⟩)

def answer (mode citizen x old buyer : Nat) : Option (List Nat) := do
  let .ok a := previous mode citizen x old buyer | none
  let xs := record x old buyer
  let f := {sample with citizen:=citizen==1}
  let v := source .paragraph f ⟨10,0⟩
  let z := totals .paragraph f ⟨10,0⟩ xs
  let p := actual f .item z
  let q := actual f .net z
  match a.basis with
  | .outsideParagraph =>
    if v = .outside then some [0,0,0,0,0] else none
  | k =>
    if a.solidary.remaining=p.openSum ∧ a.excess=p.excess ∧
        a.necessaryIncrease=p.base ∧ a.fromOld=z.old ∧ a.fromNew=z.buyer ∧
        ((k = .article382 ∧ v = .usual) ∨ (k = .plenum18 ∧ v = .outside ∧ mode=1))
    then some [if k = .article382 then 1 else 2,p.openSum,q.openSum,p.excess,q.excess]
    else none

theorem cases :
    answer 0 1 10 10 5 = some [1,45,15,0,0] ∧
    answer 0 0 10 10 5 = some [0,0,0,0,0] ∧
    answer 1 0 10 10 5 = some [2,45,15,0,0] ∧
    answer 0 1 45 40 30 = some [1,0,0,5,5] := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Cost.Archive
