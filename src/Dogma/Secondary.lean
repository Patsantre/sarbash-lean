import Dogma.ActiveArchive
import Dogma.AgainstLoan




set_option autoImplicit false
namespace Dogma.Secondary

inductive Origin where
  | statute | contract | regulation | clause
  | security (secondary : Bool)
  | company (owners : List Person) (capital paid : Nat)
  | benefit
  deriving DecidableEq, Repr

inductive Version where | summary | citation
  deriving DecidableEq, Repr
inductive Status where | joint | subsidiary
  deriving DecidableEq, Repr

structure Relation where
  debt : Bond
  additional : Person
  bound : Nat
  opened : Moment
  basis : Origin
  effective : Bool
  deriving Repr, DecidableEq

def external (a : Relation) :=
  a.debt.debtor != a.debt.creditor && a.additional != a.debt.debtor &&
    a.additional != a.debt.creditor && a.effective && decide (0 < a.debt.units ∧ 0 < a.bound)

def regime (v : Version) (p : Person) : Origin → Option Status
  | .statute | .contract | .security true => some .subsidiary
  | .security false => some .joint
  | .regulation | .clause => if v == Version.citation then some .subsidiary else none
  | .company owners capital paid =>
    if p ∈ owners ∧ paid < capital then some .subsidiary else none
  | .benefit => none

def named (v : Version) (p : Person) (o : Origin) :=
  o = .statute ∨ o = .contract ∨ o = .security true ∨
  ((o = .regulation ∨ o = .clause) ∧ v = .citation) ∨
  (∃ xs n m, o = .company xs n m ∧ p ∈ xs ∧ m < n)

theorem regime_iff (v : Version) (p : Person) (o : Origin) :
    regime v p o = some .subsidiary ↔ named v p o := by
  cases o with
  | security b => cases b <;> simp [regime,named]
  | _ => simp [regime,named,and_assoc]

def existsAt (v : Version) (a : Relation) (t : Moment) :=
  external a && a.opened.through t && decide (regime v a.additional a.basis = some .subsidiary)

def Established (v : Version) (a : Relation) (t : Moment) :=
  a.debt.debtor ≠ a.debt.creditor ∧ a.additional ≠ a.debt.debtor ∧
    a.additional ≠ a.debt.creditor ∧ a.effective = true ∧ 0 < a.debt.units ∧ 0 < a.bound ∧
    a.opened.through t = true ∧ named v a.additional a.basis

theorem source_iff (v : Version) (a : Relation) (t : Moment) :
    existsAt v a t = true ↔ Established v a t := by
  simp [existsAt,external,Established,regime_iff,and_assoc]

def main (a : Relation) (p q : Person) := a.debt.creditor == p && a.debt.debtor == q
def additional (v : Version) (a : Relation) (p q : Person) (t : Moment) :=
  a.debt.creditor == p && a.additional == q && existsAt v a t

theorem separate (v : Version) (a : Relation) (p q : Person) (t : Moment)
    (s : additional v a p q t = true) : main a p q = false := by
  simp [additional,source_iff] at s
  simp [main,←s.1.2,Ne.symm s.2.2.1]

structure Request where
  debtor : Person
  creditor : Person
  key : Key
  amount : Nat
  deadline : Option Moment
  deriving DecidableEq, Repr

abbrev Call := Item Request

structure Reply where
  toId : Key
  fromParty : Person
  recipient : Person
  refused : Nat
  received : Option Moment
  deriving DecidableEq, Repr

abbrev Answer := Item Reply

def addressed (a : Relation) (due cut : Moment) (c : Call) :=
  c.deal == a.debt.deal && c.what.key == a.debt.key && main a c.what.creditor c.what.debtor &&
    decide (0 < c.what.amount ∧ c.what.amount ≤ a.debt.units) && due.through c.time &&
    c.time.earlier cut && c.what.deadline.all (fun k => c.time.through k)

theorem addressed_iff (a : Relation) (due cut : Moment) (c : Call) :
    addressed a due cut c = true ↔
      c.deal = a.debt.deal ∧ c.what.key = a.debt.key ∧
      a.debt.creditor = c.what.creditor ∧ a.debt.debtor = c.what.debtor ∧
      0 < c.what.amount ∧ c.what.amount ≤ a.debt.units ∧ due.through c.time = true ∧
      c.time.earlier cut = true ∧ (∀ k, c.what.deadline = some k → c.time.through k = true) := by
  unfold addressed;cases c.what.deadline <;> simp [main,Option.all,and_assoc]

def valid (c : Call) (r : Answer) :=
  c.deal == r.deal && c.uid != r.uid && r.what.toId == c.uid &&
    r.what.fromParty == c.what.debtor && r.what.recipient == c.what.creditor &&
    decide (r.what.refused ≤ c.what.amount) && c.time.earlier r.time &&
    r.what.received.all (fun k => r.time.through k)

theorem valid_iff (c : Call) (r : Answer) :
    valid c r = true ↔
      c.deal = r.deal ∧ c.uid ≠ r.uid ∧ r.what.toId = c.uid ∧
      r.what.fromParty = c.what.debtor ∧ r.what.recipient = c.what.creditor ∧
      r.what.refused ≤ c.what.amount ∧ c.time.earlier r.time = true ∧
      ∀ k, r.what.received = some k → r.time.through k = true := by
  unfold valid;cases r.what.received <;> simp [Option.all,and_assoc]

end Dogma.Secondary
