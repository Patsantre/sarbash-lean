import Dogma.DepositEntry




set_option autoImplicit false
namespace Dogma.Deposit
inductive Payee where
  | buyer | seller
  deriving Repr, DecidableEq

def Payee.who (f : File) : Payee → Person
  | .buyer => f.debt.debtor
  | .seller => f.debt.creditor

inductive Move where
  | told | clear | arrives | sent | request (letter : Key)
  | title (property : Key) | satisfied (condition : Key)
  | paid (to : Payee) (asset : Object) (units : Nat)
  deriving Repr, DecidableEq

structure Entry where
  account : Key
  debt : Key
  byParty : Person
  towards : Person
  move : Move
  deriving Repr, DecidableEq

abbrev Step := Item Entry
abbrev Tape := List Step

def part (xs : Tape) (cut : Moment) := xs.filter (fun e => e.time.through cut)

theorem part_iff (xs : Tape) (cut : Moment) (e : Step) :
    e ∈ part xs cut ↔ e ∈ xs ∧ e.time.through cut = true := by simp [part,List.mem_filter]

def has (xs : Tape) (m : Move) := xs.any (fun e => e.what.move == m)
theorem has_iff (xs : Tape) (m : Move) :
    has xs m = true ↔ ∃ e ∈ xs, e.what.move = m := by simp [has,List.any_eq_true]

def route (f : File) : Move → Person × Person
  | .told => (f.office.who,f.debt.creditor)
  | .clear | .arrives => (f.debt.creditor,f.office.who)
  | .sent | .request _ => (f.debt.debtor,f.office.who)
  | .title _ | .satisfied _ => (f.debt.creditor,f.debt.debtor)
  | .paid k _ _ => (f.office.who,Payee.who f k)

def before (xs : Tape) (t : Moment) (p : Step → Bool) :=
  xs.any (fun e => e.time.earlier t && p e)

theorem before_iff (xs : Tape) (t : Moment) (p : Step → Bool) :
    before xs t p = true ↔ ∃ e ∈ xs, e.time.earlier t = true ∧ p e = true := by
  simp [before,List.any_eq_true]

def authentic (f : File) (d : Contribution) (xs : Tape) (e : Step) :=
  e.uid != d.receipt.uid && e.deal == f.debt.deal && e.what.account == d.receipt.uid &&
  e.what.debt == f.debt.key && d.receipt.time.earlier e.time &&
  (e.what.byParty,e.what.towards) == route f e.what.move &&
  match e.what.move with
  | .request key => before xs e.time (fun a => a.uid == key && a.what.move == .sent)
  | .paid _ o n => o == f.debt.object && n == f.debt.units
  | _ => true

def Proper (f : File) (d : Contribution) (xs : Tape) (e : Step) :=
  e.uid ≠ d.receipt.uid ∧ e.deal = f.debt.deal ∧ e.what.account = d.receipt.uid ∧
  e.what.debt = f.debt.key ∧ d.receipt.time.earlier e.time = true ∧
  (e.what.byParty,e.what.towards) = route f e.what.move ∧
  match e.what.move with
  | .request key => ∃ a ∈ xs, a.time.earlier e.time = true ∧ a.uid = key ∧ a.what.move = .sent
  | .paid _ o n => o = f.debt.object ∧ n = f.debt.units
  | _ => True

theorem authentic_iff (f : File) (d : Contribution) (xs : Tape) (e : Step) :
    authentic f d xs e = true ↔ Proper f d xs e := by
  unfold authentic Proper
  cases e.what.move <;> simp [before_iff,and_assoc]

def valid (f : File) (d : Contribution) (xs : Tape) :=
  Trace.ordered xs && xs.all (authentic f d xs)

def Valid (f : File) (d : Contribution) (xs : Tape) :=
  Trace.Admissible xs ∧ ∀ e ∈ xs, Proper f d xs e

theorem valid_iff (f : File) (d : Contribution) (xs : Tape) :
    valid f d xs = true ↔ Valid f d xs := by
  simp [valid,Valid,Trace.ordered_iff,List.all_eq_true,authentic_iff]

theorem notice (f : File) (d : Contribution) (xs : Tape) (v : Valid f d xs)
    (h : has xs .told = true) : ∃ e ∈ xs, e.what.move = .told ∧
      e.what.byParty = f.office.who ∧ e.what.towards = f.debt.creditor ∧
      d.receipt.time.earlier e.time = true := by
  obtain ⟨e,m,k⟩ := (has_iff _ _).mp h
  have w := (v.2 e m).2.2.2.2
  have y := w.2.1
  simp [k,route] at y
  exact ⟨e,m,k,y.1,y.2,w.1⟩

def permits (f : File) (xs : Tape) :=
  match release f with
  | .simple => compulsory f || has xs .clear
  | .title k => has xs (.title k)
  | .other k => has xs (.satisfied k)

theorem after_title (f : File) (xs : Tape) (k : Key) (h : release f = .title k) :
    permits f xs = true ↔ ∃ e ∈ xs, e.what.move = .title k := by
  simp [permits,h,has_iff]

theorem after_clear (f : File) (xs : Tape) (h : compulsory f = false) :
    permits f xs = true ↔ ∃ e ∈ xs, e.what.move = .clear := by
  simp [permits,release,h,has_iff]

end Dogma.Deposit
