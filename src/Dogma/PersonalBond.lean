import Dogma.BackingEnd
import Obligations.Surety
set_option autoImplicit false
namespace Dogma.Personal
open Obligations.Surety
abbrev Instrument := Terms Key Person
abbrev Exposure := Debt Key Person

def distinct (d k p : Person) := d != p && k != p && k != d

def contract : Formation → Bool
  | .writtenAgreement | .writtenOfferAccepted => true
  | _ => false

def identified (i : Instrument) :=
  match i.scope with
  | .specified _ => true
  | .undetermined => false
  | .allExistingAndFuture => decide (i.formation = Formation.byLaw true) ||
      (i.business && i.totalPaymentLimit.isSome)

def Defined (i : Instrument) :=
  (∃ k, i.scope=.specified k) ∨
  (i.scope=.allExistingAndFuture ∧
    (i.formation=.byLaw true ∨ i.business=true ∧ ∃ n, i.totalPaymentLimit=some n))

theorem defined_iff (i : Instrument) : identified i=true ↔ Defined i := by
  cases k : i.scope <;> cases f : i.totalPaymentLimit <;>
    simp [identified,Defined,k,f,Bool.or_eq_true]

def Founded (i : Instrument) :=
  i.debtor≠i.surety ∧ i.creditor≠i.surety ∧ i.creditor≠i.debtor ∧
  (contract i.formation=true ∨ i.formation=.byLaw true) ∧ Defined i

theorem founded (i : Instrument) : i.check=.ok () ↔ Founded i := by
  rw [Founded,←defined_iff]
  by_cases eq : i.debtor=i.surety ∨ i.creditor=i.surety ∨ i.creditor=i.debtor
  · rcases eq with h | h | h <;>
      simp [Terms.check,h,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  simp only [not_or] at eq
  obtain ⟨a,b,c⟩ := eq
  have chk := show ∀ f : Formation, contract f=true ↔
     f=.writtenAgreement ∨ f=.writtenOfferAccepted from by
       intro f;cases f <;> simp [contract]
  rw [chk]
  cases h : i.formation <;>
    simp [Terms.check,a,b,c,h,bind,Except.bind,pure,Except.pure]
  all_goals try cases ‹Bool›
  all_goals cases s : i.scope <;> simp [identified,h,s,bind,Except.bind,pure,Except.pure]
  all_goals cases j : i.totalPaymentLimit <;> cases k : i.business <;> simp [j,k] <;> decide

theorem selected (i : Instrument) (b : Bond) :
    i.selects b.key b.debtor b.creditor=true ↔
      b.debtor=i.debtor ∧ b.creditor=i.creditor ∧
        (i.scope=.specified b.key ∨ i.scope=.allExistingAndFuture) := by
  cases s : i.scope <;> simp [Terms.selects,s,and_assoc]

inductive Text where | citation | author
  deriving Repr, DecidableEq
inductive Defect where | noPact | invalid | void | missingFact | nothing
  deriving Repr, DecidableEq
def form (v : Text) : Formation → Defect
  | .notAgreed => .noPact
  | .oralAgreement => if v=.citation then .invalid else .void
  | .byLaw false => .missingFact
  | _ => .nothing

theorem writing (v : Text) (f : Formation) :
    form v f=.nothing ↔ contract f=true ∨ f=.byLaw true := by
  cases v <;> cases f <;> simp [form,contract] <;> cases ‹Bool› <;> decide

inductive Reference where | printed | subject
  deriving DecidableEq, Repr
def paragraph : Reference → Nat
  | .printed => 4
  | .subject => 3
def addresses : Nat → List Nat
  | 3 => [1015,1016,1017,1018,1019,1022,1023,1024]
  | 4 => [1025,1026,1027,1028,1031,1032,1033,1034,1035,1036]
  | _ => []
theorem difference :
    paragraph .printed≠paragraph .subject ∧ 1019 ∈ addresses (paragraph .subject) ∧
    1019 ∉ addresses (paragraph .printed) ∧ form .citation .oralAgreement=.invalid ∧
    form .author .oralAgreement=.void ∧ form .citation .writtenAgreement=.nothing ∧
    form .author .writtenOfferAccepted=.nothing := by decide

inductive Motive where | family | group | partnership | risk | request | other
  deriving Repr, DecidableEq
structure Fee where
  betweenK : Person
  betweenD : Person
  promised : Nat
  recipient : Option Person
  deriving Repr, DecidableEq



def extra (i : Instrument) (x : Fee) : List Nat :=
  if x.betweenK != i.creditor || x.betweenD != i.debtor || !distinct i.debtor i.creditor i.surety then []
  else if x.promised=0 then [0] else
  match x.recipient with
  | none => [0,x.promised]
  | some q => if q=i.surety then [x.promised] else if q=i.creditor then [0] else []

def beneficiary (i : Instrument) (_why : Motive) (_side : Fee) :=
  (i.creditor,i.surety,i.totalPaymentLimit)
theorem irrelevant (i : Instrument) (m n : Motive) (x y : Fee) :
    beneficiary i m x=beneficiary i n y := rfl

theorem unspecified (i : Instrument) (n y : Nat) (ne : distinct i.debtor i.creditor i.surety=true) :
    y ∈ extra i ⟨i.creditor,i.debtor,n,none⟩ ↔ y=0 ∨ y=n := by
  by_cases h : n=0 <;> simp [extra,h,ne]

end Dogma.Personal
