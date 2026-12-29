import Dogma.PledgeFirstTests
import Dogma.PledgeOutside
set_option autoImplicit false
set_option maxHeartbeats 11500000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender

namespace Check
open Trial
def otherLoss (t : Moment) :=
  let i:=caseAt 5 6 t
  {i with facts:={i.facts with b:={i.facts.b with key:=70},securedDebt:=70}}
def atOther (i : Input) (a := On.beforeRefusal) :=
  (Lost.linked i.facts, (basis .start Lost.law i).isSome,
    (byOffer .start Lost.law i (.death heirs) .atRefusal a
      ⟨[],[]⟩).map (·.net))
def respite (q : Nat) (other reversed : Bool) :=
  let i:=active (caseAt q 6) (fun day => day != 3)
  {i with offer:=i.offer.map fun o : Offer =>
     let id:=o.request.offered.uid
     let k:=i.file.payment.primary.b.creditor
     let d:= Refusal.Denial.mk id (if other then k+1 else k) ⟨3,0⟩
     let g:= Refusal.Denial.mk id k ⟨4,0⟩
     {o with denials:=if reversed then [g,d] else [d,g]}}
def answerGap (q : Nat) (s : Duration) (other reversed := false) :=
  (compareDuration .start Lost.law (respite q other reversed) .initial .atRefusal
    .beforeRefusal ⟨[],[]⟩ s).map summary

def otherPerson :=
  let i:=caseAt 5 6 ⟨3,0⟩
  {i with facts:={i.facts with p:=44}}
def otherLien :=
  let i:=caseAt 5 6 ⟨3,0⟩
  {i with facts:={i.facts with pledge:=44,affectedPledge:=44}}
def otherDeal :=
  let i:=caseAt 5 6 ⟨3,0⟩
  {i with facts:={i.facts with b:={i.facts.b with deal:=44}}}

theorem noForeign :
    atOther (otherLoss ⟨1,3⟩)=(true,false,some .needEvidence) ∧
    atOther (otherLoss ⟨3,0⟩)=(true,false,some .needEvidence) ∧
    atOther otherPerson=(true,false,some .needEvidence) ∧
    atOther otherLien=(true,false,some .needEvidence) ∧
    atOther otherDeal=(true,false,some .needEvidence) ∧
    atOther (otherLoss ⟨3,0⟩) .face=(true,false,some .independent) ∧
    run (caseAt 5 6 ⟨3,0⟩) .beforeRefusal 1=some (face,.declined .declinedOwn) ∧
    run (caseAt 4 6 ⟨3,0⟩) .beforeRefusal 1=some (none,.missing) := by
  repeat' first | apply And.intro | rfl

theorem interruption :
    answerGap 10 .firstReply false false=all_ ∧
    answerGap 10 .standing false false=all_ ∧
    answerGap 10 .firstAddressed false false=some (none,.missing) ∧
    answerGap 10 .firstAddressed false true=some (none,.missing) ∧
    answerGap 10 .firstAddressed true true=all_ ∧
    answerGap 5 .firstAddressed false false=some (none,.missing) ∧
    answerGap 5 .firstReply false false=some (face,.missing) := by
  repeat' first | apply And.intro | rfl
end Check

end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
