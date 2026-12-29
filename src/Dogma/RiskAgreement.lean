import Dogma.CompoundTests


set_option autoImplicit false
namespace Dogma.Indemnify
inductive Kind where
  | ordinary | corporate | shares | participation
  deriving DecidableEq, Repr
inductive Place where | clause | standalone deriving DecidableEq, Repr
structure Party where
  person : Person
  individual : Bool
  business : Bool
  member : Bool
  deriving DecidableEq, Repr
inductive Syntax where | both | saleOnly deriving DecidableEq, Repr
inductive Location where | included | equivalent deriving DecidableEq, Repr
structure Parties where
  obligor : Party
  claimant : Party
  kind : Kind
  place : Place
  deriving DecidableEq, Repr

def eligible (v : Syntax) (w : Location) (x : Parties) :=
  (x.obligor.business && x.claimant.business) ||
    ((x.place==.clause || w==.equivalent) && x.kind != Kind.ordinary &&
      (x.obligor.individual || x.claimant.individual || (v==.saleOnly && x.kind==.corporate)))

theorem parties (v w x) : eligible v w x=true ↔
    (x.obligor.business=true ∧ x.claimant.business=true) ∨
      ((x.place=.clause ∨ w=.equivalent) ∧ x.kind≠.ordinary ∧
      (x.obligor.individual=true ∨ x.claimant.individual=true ∨ (v=.saleOnly ∧ x.kind=.corporate))) := by
  simp [eligible,and_assoc,or_assoc]
theorem grammar (w x) :
    (eligible .both w x=false ∧ eligible .saleOnly w x=true) ↔
      ¬(x.obligor.business=true ∧ x.claimant.business=true) ∧
      (x.place=.clause ∨ w=.equivalent) ∧ x.kind=.corporate ∧
      x.obligor.individual=false ∧ x.claimant.individual=false := by
  cases a : x.obligor.individual <;> cases b : x.claimant.individual <;>
    cases c : x.kind <;> cases d : (x.obligor.business && x.claimant.business) <;>
    simp [eligible,a,b,c,d,← Bool.and_eq_true] <;>
    cases x.place <;> cases w <;> decide
theorem membership (v w x a b) :
    eligible v w {x with obligor:={x.obligor with member:=a},claimant:={x.claimant with member:=b}}=
    eligible v w x := rfl

inductive Risk where
  | impossibility | restriction (k : Key) | suit (party : Person)
  | tax (agency : Person) | vote (party : Person) (expected : Nat)
  | damage (asset : Key) | other (k : Key)
  deriving DecidableEq, Repr
inductive Subject where
  | own (head : Key)
  | indirect (company : Person) (head : Key)
  | depreciation (company : Person) (head : Key)
  deriving DecidableEq, Repr
inductive Rate where
  | fixed (n : Nat)
  | fraction (bps : Nat) (cap : Option Nat)
  | ceilingOnly (cap : Nat)
  | missing
  deriving DecidableEq, Repr

structure Agreement where
  group : Parties
  contract : Deal
  main : Key
  duty : Key
  currency : Key
  agreed : Moment
  ownValid : Bool
  risk : Risk
  target : Person
  subject : Subject
  rate : Rate
  deriving DecidableEq, Repr
structure Incident where
  key : Key
  contract : Deal
  target : Person
  risk : Risk
  date : Moment
  related : Bool
  causedByBreach : Bool
  separateBreach : Bool
  deriving DecidableEq, Repr
def names (a : Agreement) (i : Incident) (u : Moment) :=
  a.group.obligor.person != a.group.claimant.person && a.duty != a.main &&
    a.contract==i.contract && a.risk==i.risk && a.target==i.target && i.date.inside a.agreed u &&
    i.related && !i.causedByBreach
def occurs (v w) (a : Agreement) (i : Incident) (u : Moment) :=
  eligible v w a.group && a.ownValid && names a i u

theorem event (v w a i u) :
    occurs v w a i u=true ↔
    eligible v w a.group=true ∧ a.ownValid=true ∧
    a.group.obligor.person≠a.group.claimant.person ∧ a.duty≠a.main ∧
    a.contract=i.contract ∧ a.risk=i.risk ∧ a.target=i.target ∧
    a.agreed.through i.date=true ∧ i.date.through u=true ∧ i.related=true ∧
    i.causedByBreach=false := by simp [occurs,names,Moment.inside,and_assoc]
theorem different (v w a i u b) :
    occurs v w a {i with separateBreach:=b} u=occurs v w a i u := rfl
theorem incapable (v w a) (i : Incident) (u) :
    occurs v w a {i with causedByBreach:=true} u=false := by
  simp [occurs,names]
def obligation (a : Agreement) (n : Nat) : Bond :=
  ⟨a.duty,a.contract,a.main,.agreement,a.group.obligor.person,
    a.group.claimant.person,.doAct,.money a.currency,n⟩
theorem recipient (a n e) (h : Qualifies (obligation a n) e) :
    e.what.recipient=a.group.claimant.person ∧ e.what.giver=a.group.obligor.person ∧
    e.what.forKey=a.duty ∧ e.deal=a.contract := by
  exact ⟨h.2.2.1.2.1.symm,h.2.2.1.1.symm,h.2.1,h.1⟩

structure Ballot where
  voter : Person
  linked : Person
  vote : Nat
  deriving DecidableEq, Repr
def upset (a : Agreement) (b : Ballot) :=
  match a.risk with
  | .vote who expected =>
    b.voter==who && b.linked==a.group.obligor.person &&
    b.voter != a.group.obligor.person && b.voter != a.group.claimant.person && b.vote != expected
  | _ => false
theorem contrary (a b) : upset a b=true ↔
    ∃ v, a.risk=.vote b.voter v ∧ b.linked=a.group.obligor.person ∧
      b.voter≠a.group.obligor.person ∧ b.voter≠a.group.claimant.person ∧ b.vote≠v := by
  cases h : a.risk <;> simp [upset,h,and_assoc] <;> exact fun _ _ _ _ => eq_comm
end Dogma.Indemnify
