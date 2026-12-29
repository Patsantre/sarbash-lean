import Dogma.SuretyFeeLedger
import Dogma.PactMotivePoint




set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
namespace Dogma.SuretyFee.Tests
open Personal.Promise Personal.Promise.Triangle
open Personal.Promise.Triangle.Tests (free q other pact)
open Backing.Schedule.Tests (price payment)
open PactMotive.Tests (fromThird cut mixed result18)
open Exchange.Dependency (Term)



def cash (n : Nat) (g : Term := .outside) : Row :=
  ⟨⟨101,19,100,.agreement,1,2,.doAct,.money 1,n⟩,100,g⟩
def service (g : Term) : Row :=
  ⟨⟨102,19,100,.agreement,1,2,.doAct,.service 8,2⟩,100,g⟩
def copy (n : Nat) : Sheet := ⟨19,some (cash n),[]⟩
def both (s : Sheet) (complete : Bool := true) : File :=
  ⟨free (s.amount.getD 0),s,s,complete⟩
def silent := both ⟨19,none,[]⟩
def zero := both (copy 0)
def ten := both (copy 10)
def split (a b : Nat) : File := ⟨mixed a b,copy a,copy b,true⟩
def work (g : Term) := both ⟨19,none,[service g]⟩
def inKind := work (.receive 102 2)
def silentText : Findings := ⟨none,.no,.no⟩
def tenText : Findings := ⟨some 10,.yes,.no⟩
def checkAt (f : File) := inspect f (price 42) cut

theorem price_cases :
    checkAt silent = some silentText ∧
    checkAt {silent with exhaustive := false} = some ⟨none,.unknown,.unknown⟩ ∧
    checkAt zero = some ⟨some 0,.no,.no⟩ ∧
    checkAt {zero with exhaustive := false} = some ⟨some 0,.unknown,.unknown⟩ ∧
    checkAt {silent with surety := copy 0} = none ∧
    checkAt (split 10 10) = some tenText ∧
    checkAt (split 100 100) = some ⟨some 100,.yes,.no⟩ ∧
    checkAt (split 10 100) = none ∧ checkAt (split 100 10) = none ∧
    checkAt (split 0 10) = none ∧ checkAt (split 10 0) = none ∧
    checkAt {ten with doc := mixed 10 100} = none ∧
    checkAt {ten with surety := copy 100} = none ∧
    checkAt {ten with doc := free 100} = none := by
  repeat' first | apply And.intro | rfl

theorem thresholds :
    checkAt inKind = some ⟨none,.yes,.yes⟩ ∧
    checkAt {inKind with exhaustive := false} = some ⟨none,.yes,.yes⟩ ∧
    checkAt (both ⟨19,some (cash 0),[service (.receive 102 2)]⟩) =
      some ⟨some 0,.yes,.yes⟩ ∧
    checkAt (work .outside) = some ⟨none,.yes,.no⟩ ∧
    checkAt (work (.receive 102 0)) = some ⟨none,.yes,.no⟩ ∧
    checkAt (work (.receive 102 3)) = some ⟨none,.yes,.no⟩ ∧
    checkAt (work (.receive 7 2)) = none ∧
    checkAt (both ⟨19,some (cash 10 (.receive 101 10)),[]⟩) =
      some ⟨some 10,.yes,.yes⟩ ∧
    checkAt {inKind with surety := (work .outside).surety} = none ∧
    checkAt {inKind with surety := silent.surety} = none := by
  repeat' first | apply And.intro | rfl



def vary (g : Bond → Bond) :=
  let u := service (.receive 102 2)
  both ⟨19,none,[{u with duty := g u.duty}]⟩

theorem foreign_row :
    checkAt (vary id) = some ⟨none,.yes,.yes⟩ ∧
    checkAt (vary (fun b => {b with deal := 20})) = none ∧
    checkAt (vary (fun b => {b with source := 99})) = none ∧
    checkAt (vary (fun b => {b with debtor := 0})) = none ∧
    checkAt (vary (fun b => {b with creditor := 0})) = none ∧
    checkAt (vary (fun b => {b with units := 0})) = none ∧
    checkAt (vary (fun b => {b with object := .money 1})) = none ∧
    checkAt (both ⟨19,none,[{service .outside with target := 7}]⟩) = none ∧
    checkAt (both ⟨19,none,[service .outside,service .outside]⟩) = none ∧
    checkAt {silent with doc := {free 0 with giver := {(free 0).giver with who := 0}}} = none ∧
    checkAt {ten with doc := {free 10 with giver := {(free 10).giver with date := ⟨10,3⟩}}} = none ∧
    inspect ten (price 42) ⟨1,2⟩ = some tenText ∧
    run ten (price 42) ⟨1,2⟩ [] = none := by
  repeat' first | apply And.intro | rfl

def reward := fromThird 3
def tape (n : Nat) : Tape := [payment 40 ⟨5,1⟩ 2,reward.payment,payment n ⟨10,1⟩]
def result17 : Bool × Receipts.View := (false,⟨⟨83,17,0⟩,some (q 17)⟩)




theorem changed_second :
    PactMotive.examine (mixed 10 10) (price 42) cut (some reward) =
      some ⟨.stipulated 1 2 10,none,some reward,result18⟩ ∧
    PactMotive.examine (mixed 10 10) (price 43) cut (some reward) =
      some ⟨.stipulated 1 2 10,none,some reward,result17⟩ ∧
    run (split 10 10) (price 42) cut (tape 42) (some reward) =
      some ⟨tenText,none,0,[reward.payment],some reward,result18⟩ ∧
    run (split 10 10) (price 43) cut (tape 43) (some reward) =
      some ⟨tenText,none,0,[reward.payment],some reward,result17⟩ ∧
    run (split 100 100) (price 42) cut (tape 42) (some reward) =
      some ⟨⟨some 100,.yes,.no⟩,none,0,[reward.payment],some reward,result18⟩ ∧
    run (split 10 100) (price 42) cut (tape 42) (some reward) = none ∧
    run (split 10 100) (price 43) cut (tape 43) (some reward) = none ∧
    run ten (price 42) cut (tape 43) (some reward) = none := by
  repeat' first | apply And.intro | rfl

theorem witness :
    Admissible (split 10 10) (price 43) cut (tape 43) ∧
    OwesUnder (split 10 10).doc (price 43) cut (q 17) := by
  apply (claim_iff _ _ _ _ (some reward) _).mp
  exact ⟨_,changed_second.2.2.2.1,rfl⟩



def debt10 := payment 10 ⟨5,1⟩ 2
def fee10 := Exchange.sent (cash 10).duty 10 4 ⟨6,0⟩
def debtorReward : PactMotive.Reward :=
  ⟨100,7,⟨4,29,⟨6,0⟩,⟨103,0,2,.money 1,10⟩⟩⟩
def plan10 := {price 42 with paid := [debt10]}
def outstanding : Bool × Receipts.View := (false,⟨⟨10,90,0⟩,some (q 30)⟩)
def otherContract := {fee10 with deal := 29}
def sideDoc := {silent with doc := {silent.doc with side := some ⟨1,0,10,none⟩}}

theorem two_payments :
    run ten plan10 cut [debt10,fee10] =
      some ⟨tenText,none,10,[],none,outstanding⟩ ∧
    run ten plan10 cut [debt10,otherContract] =
      some ⟨tenText,none,0,[otherContract],none,outstanding⟩ ∧
    run silent plan10 cut [debt10,otherContract] =
      some ⟨silentText,none,0,[otherContract],none,outstanding⟩ ∧
    run sideDoc plan10 cut [debt10,debtorReward.payment] (some debtorReward) =
      some ⟨silentText,some [0,10],0,[debtorReward.payment],some debtorReward,outstanding⟩ ∧
    run sideDoc plan10 cut [debt10] (some debtorReward) =
      some ⟨silentText,some [0,10],0,[],none,outstanding⟩ ∧
    run sideDoc plan10 cut [debt10,debtorReward.payment] (some {debtorReward with principal := 8}) =
      some ⟨silentText,some [0,10],0,[debtorReward.payment],none,outstanding⟩ ∧
    run ten {plan10 with paid := [debt10,fee10]} cut [debt10,fee10] = none ∧
    run ten plan10 cut [debt10,{fee10 with uid := debt10.uid}] = none ∧
    run ten plan10 cut [debt10,{fee10 with time := debt10.time}] = none ∧
    run ten plan10 cut [debt10,{fee10 with what := {fee10.what with forKey := 7}}] = none ∧
    run ten plan10 cut [debt10,{fee10 with what := {fee10.what with giver := 0}}] = none ∧
    run ten plan10 cut [debt10,fee10,fee10] = none := by
  repeat' first | apply And.intro | rfl




def act (n : Nat) := Exchange.sent (service .outside).duty n 4 ⟨6,0⟩
def opened (n : Nat) :=
  let r := service (.receive 102 2)
  activated inKind plan10 cut [debt10,act n] false r

theorem service_threshold :
    run inKind plan10 cut [debt10] =
      some ⟨⟨none,.yes,.yes⟩,none,0,[],none,outstanding⟩ ∧
    run inKind plan10 cut [debt10,act 2] =
      some ⟨⟨none,.yes,.yes⟩,none,0,[],none,outstanding⟩ ∧
    opened 1 = false ∧ opened 2 = true ∧
    activated inKind plan10 cut [debt10,act 2] false (service (.receive 102 1)) = false ∧
    activated inKind plan10 cut [debt10,{act 2 with deal := 29}] false
      (service (.receive 102 2)) = false ∧
    run zero plan10 cut [debt10,fee10] = none ∧
    run silent plan10 cut [debt10,act 2] = none := by
  repeat' first | apply And.intro | rfl

theorem motive_changes :
    run {ten with doc := {ten.doc with motive := .request}} plan10 cut [debt10,fee10] =
      some ⟨tenText,none,10,[],none,outstanding⟩ ∧
    run {ten with doc := {ten.doc with motive := .family}} plan10 cut [debt10,fee10] =
      some ⟨tenText,none,10,[],none,outstanding⟩ ∧
    run {ten with doc := {ten.doc with motive := .family, giver := {ten.doc.giver with who := 0}}}
      plan10 cut [debt10,fee10] = none := by
  repeat' first | apply And.intro | rfl




theorem lost_information :
    PactMotive.confirm inKind.doc plan10 cut = some .ordinary ∧
    PactMotive.confirm silent.doc plan10 cut = some .ordinary ∧
    PactMotive.confirm zero.doc plan10 cut = some .ordinary ∧
    PactMotive.examine (PactMotive.withFee (split 10 100).doc 0) (price 42) cut =
      some ⟨.ordinary,none,none,result18⟩ ∧
    inspect (split 10 100) (price 42) cut = none ∧
    inspect inKind plan10 cut = some ⟨none,.yes,.yes⟩ ∧
    inspect ten plan10 cut = some ⟨some 10,.yes,.no⟩ := by
  repeat' first | apply And.intro | rfl

theorem refutations :
    (¬ ∀ f p t, Agreed f p t → f.lender.amount = none → ¬ Dependent f p) ∧
    (¬ ∀ f p t, Agreed f p t → Offered f p → Dependent f p) := by
  obtain ⟨a,_,_,_,d⟩ := (inspect_iff ..).mp lost_information.2.2.2.2.2.1
  obtain ⟨b,_,_,o,n⟩ := (inspect_iff ..).mp lost_information.2.2.2.2.2.2
  change Dependent inKind plan10 at d
  change Offered ten plan10 at o
  change _ ∧ ¬ Dependent ten plan10 at n
  exact ⟨fun h => h _ _ _ a rfl d, fun h => n.2 (h _ _ _ b o)⟩

end Dogma.SuretyFee.Tests
