import Obligations.StatutoryDebtAccount
import Dogma.PledgeFourthParty
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Company
open Obligations.StatutoryDebt
open Denial

abbrev Form := Obligations.ClaimTransfer.Statutory.Reorganization
abbrev Proof := Obligations.ClaimTransfer.Statutory.Evidence
abbrev Prior := Obligations.StatutoryDebt.Case Key Person Nat



structure Record where
  id : Key
  occurred : Moment
  form : Form
  registration : Proof
  allocation : Allocation Person
  known : Moment
  ordinary : Bool

def clock (m : Moment) : Obligations.Surety.Moment := ⟨m.day,m.pos⟩



def convert (i : Input) (x : Record) : Prior :=
  let b := i.file.payment.primary.b
  let d := i.file.payment.primary.terms.due.day
  {ref:=⟨b.deal,b.key,x.id,b.debtor,b.creditor,clock x.occurred⟩
   debt:={contract:=b.deal
          claim:=⟨b.key,b.debtor,b.creditor,i.data.currency,b.units,true,.ordinary⟩
          exercise:={maturity:=.fixed ⟨d,d,Nat.le_refl d⟩}
          time:=clock i.data.born
          includeOpening:=true
          through:=clock x.known}
   ground:=.reorganization x.form x.registration x.allocation
   establishedThrough:=clock x.known}

def caseAt (i : Input) (x : Record) (t : Moment) :=
  (convert i x).atTime (clock t) (clock x.known)

theorem recognizes (i x) :
    let b := i.file.payment.primary.b
    let f := convert i x
    f.ref=⟨b.deal,b.key,x.id,b.debtor,b.creditor,clock x.occurred⟩ ∧
    f.debt.claim=⟨b.key,b.debtor,b.creditor,i.data.currency,b.units,true,.ordinary⟩ ∧
    f.ground=.reorganization x.form x.registration x.allocation ∧
    f.consent=.ordinary ∧ f.debt.time=clock i.data.born ∧
    f.establishedThrough=clock x.known :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem votes (i x t a) :
    ({convert i x with assents:=a} : Prior).atTime (clock t) (clock x.known)=caseAt i x t :=
  Case.ordinaryIgnoresAssents (convert i x) rfl a (clock t) (clock x.known)



def located (i : Input) (x : Record) (r : Outcome Person) : Option Person :=
  match r with
  | ⟨.passed,[⟨p,.unlimited⟩],some time⟩ =>
    if time=clock x.occurred ∧ p≠i.file.payment.primary.b.debtor then some p else none
  | ⟨.sameEntity,[⟨p,.unlimited⟩],none⟩ =>
    if p=i.file.payment.primary.b.debtor then some p else none
  | _ => none

def select (i x t) := (caseAt i x t).toOption.bind (located i x)
end Dogma.Personal.Transfer.Collateral.Damage.Current.Company
