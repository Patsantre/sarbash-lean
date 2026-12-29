import Dogma.OffsetAccess
import Obligations.Security
set_option autoImplicit false
namespace Dogma.Backing
open Obligations.Security

inductive Function where | asset | furtherPerson | incentive
  deriving DecidableEq, Repr
inductive Degree where | main | partly | unstated
  deriving DecidableEq, Repr

def role : Method → Function → Degree
  | .pledge,.asset | .retention,.asset => .main
  | .securityPayment,.asset => .partly
  | .surety,.furtherPerson | .independentGuarantee,.furtherPerson => .main
  | .penalty,.incentive => .main
  | .earnest,.incentive => .partly
  | _,_ => .unstated

def methods : List Method :=
  [.penalty,.pledge,.retention,.surety,.independentGuarantee,.earnest,.securityPayment]

def named : Method → Bool
  | .other .. => false
  | _ => true
theorem included (x : Method) :
    x ∈ methods ↔ named x=true := by cases x <;> simp [methods,named]
theorem roles (x : Method) :
    (role x .asset ≠ .unstated ↔ x=.pledge ∨ x=.retention ∨ x=.securityPayment) ∧
    (role x .furtherPerson ≠ .unstated ↔ x=.surety ∨ x=.independentGuarantee) ∧
    (role x .incentive ≠ .unstated ↔ x=.penalty ∨ x=.earnest) := by
  cases x <;> simp [role]

structure Source where
  recognized : Bool
  pact : Bool
  signedByGiver : Bool
  noConflict : Bool
  deriving Repr, DecidableEq
def agreed (s : Source) := s.pact && s.signedByGiver && s.noConflict


def authorized (s : Source) : Method → Bool
  | .other .law _ => s.recognized
  | .other .agreement _ => agreed s
  | _ => true

theorem source (s : Source) (m : Method) :
    authorized s m=true ↔ m ∈ methods ∨
      (∃ n, m=.other .law n ∧ s.recognized=true) ∨
      (∃ n, m=.other .agreement n ∧ s.pact=true ∧ s.signedByGiver=true ∧ s.noConflict=true) := by
  rw [included]
  cases m <;> try simp [authorized,named]
  rename_i how n
  cases how <;> simp [authorized,named,agreed,and_assoc]

structure Relation where
  main : Bond
  method : Method
  provider : Person
  beneficiary : Person
  link : Key
  deal : Key
  deriving DecidableEq

def attaches (r : Relation) :=
  r.main.debtor != r.main.creditor && r.link==r.main.key && r.deal==r.main.deal &&
    r.beneficiary==r.main.creditor && r.provider != r.beneficiary &&
    (role r.method .furtherPerson== .unstated || r.provider != r.main.debtor)

def Tied (r : Relation) :=
  r.main.debtor≠r.main.creditor ∧ r.link=r.main.key ∧ r.deal=r.main.deal ∧
  r.beneficiary=r.main.creditor ∧ r.provider≠r.beneficiary ∧
  ((r.method=.surety ∨ r.method=.independentGuarantee) → r.provider≠r.main.debtor)

theorem attaches_iff (r : Relation) : attaches r=true ↔ Tied r := by
  have k := (roles r.method).2.1
  simp only [attaches,Tied,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,and_assoc,← k]
  by_cases e : role r.method .furtherPerson=.unstated <;> simp [e]

inductive Status where | proper | breached | pending
  deriving Repr, DecidableEq
inductive Destination where | outsider | inHands | retained | restore
  deriving Repr, DecidableEq



def title (s : Source) (asset : Key) (fromParty toParty : Person) (x : Option (Item Delivery))
    (debt : Bond) (t : Moment) (state : Status) :=
  let transfer := {debt with debtor:=fromParty,creditor:=toParty,conduct:=.doAct,object:=.thing asset}
  let real := x.any (fun e => transfer.direct e && e.time.through t && e.what.units==1)
  if !agreed s || !real || fromParty != debt.debtor || toParty != debt.creditor ||
      fromParty==toParty then Destination.outsider
  else match state with
    | .proper => .restore
    | .breached => .retained
    | .pending => .inHands

theorem noLoss (s : Source) (a d c : Key) (x : Option (Item Delivery)) (b : Bond)
    (t : Moment) (state : Status) :
    title s a d c x b t state=.retained ↔
      s.pact=true ∧ s.signedByGiver=true ∧ s.noConflict=true ∧ d=b.debtor ∧ c=b.creditor ∧ d≠c ∧
      (∃ e, x=some e ∧ Qualifies {b with debtor:=d,creditor:=c,conduct:=.doAct,object:=.thing a} e ∧
        e.time.through t=true ∧ e.what.units=1) ∧ state=.breached := by
  cases state <;> cases x <;>
    simp [title,Option.any,agreed,direct_iff,and_assoc] <;>
    (repeat' split) <;> simp_all [and_assoc,and_left_comm,and_comm]
end Dogma.Backing
