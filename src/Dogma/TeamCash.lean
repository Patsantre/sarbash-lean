import Dogma.TeamDefault



set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account

structure Entry where
  part : Person
  delivery : Delivery
  received : Bool
  deriving Repr, DecidableEq

abbrev Line := Item Entry
def past (ts : List Line) (t : Moment) := ts.filter fun y => y.time.through t
def receipts (ts : List Line) (t : Moment) := (past ts t).filter fun e => e.what.received

def belongs (v : Form) (r : Rule) (u : Moment) (e : Line) :=
  let x := e.what.delivery
  let b := v.header.debt
  e.deal==b.deal && u.earlier e.time && x.forKey==b.key && x.recipient==b.creditor &&
  x.object==b.object && decide (0<x.units) &&
  decide (x.giver ∈ b.debtor::v.header.members) &&
  v.parts.any (fun z => z.who==e.what.part && access r b.debtor [x.giver] z)

def Posted (v : Form) (r : Rule) (u : Moment) (e : Line) :=
  let x := e.what.delivery
  let b := v.header.debt
  e.deal=b.deal ∧ u.earlier e.time=true ∧ x.forKey=b.key ∧ x.recipient=b.creditor ∧
  x.object=b.object ∧ 0<x.units ∧ (x.giver ∈ b.debtor::v.header.members) ∧
  ∃ z ∈ v.parts, z.who=e.what.part ∧
    (x.giver=b.debtor ∨ r=.all ∨ r=.each ∧ x.giver=z.who ∨ r=.overlap z.who)

theorem posted (v r u e) : belongs v r u e=true ↔ Posted v r u e := by
  simp [belongs,Posted,List.any_eq_true,access_iff,and_assoc]

def total (count : Line → Bool) : List Line → Nat
  | [] => 0
  | y::ys => (if count y then y.what.delivery.units else 0) + total count ys
def paid (ts : List Line) (t : Moment) (p : Person) :=
  total (fun y => y.what.part==p) (receipts ts t)

def checks (v : Form) (s : List Sign) (u t : Moment) (r : Rule) (ts : List Line) :=
  u.through t && Cession.onMoney v.header.debt &&
  Trace.ordered (past ts t) && EventKeys.disjoint (s.filter fun x => x.time.through u) (past ts t) &&
  (receipts ts t).all (belongs v r u)

def run (v : Form) (s : List Sign) (u t : Moment) (ask : List Person) (ts : List Line) :=
  (read v).bind fun r =>
    if checks v s u t r ts then available v s u ask (paid ts t) else none

def Fair (v : Form) (s : List Sign) (u t : Moment) (r : Rule) (ts : List Line) :=
  u.through t=true ∧ Cession.onMoney v.header.debt=true ∧ Trace.Admissible (past ts t) ∧
  (∀ x ∈ s, x.time.through u=true → ∀ e ∈ ts, e.time.through t=true → x.uid≠e.uid) ∧
  ∀ e ∈ ts, e.time.through t=true → e.what.received=true → Posted v r u e

theorem fair_iff (v s u t r ts) : checks v s u t r ts=true ↔ Fair v s u t r ts := by
  simp [checks,Fair,Trace.ordered_iff,EventKeys.disjoint_iff,List.all_eq_true,
    receipts,past,List.mem_filter,posted,and_assoc]

theorem result (v s u t ask ts n) :
    run v s u t ask ts=some n ↔ ∃ r, CanAsk v s u r ask (paid ts t) ∧ Fair v s u t r ts ∧
      n=capacity r v.header.debt.debtor ask (paid ts t) v.parts := by
  simp only [run,Option.bind_eq_some]
  constructor
  · rintro ⟨r,k,h⟩;split at h
    · obtain ⟨r',g,n⟩ := (available_iff ..).mp h
      have same := Option.some.inj (k.symm.trans g.2.1)
      subst r'
      exact ⟨r,g,(fair_iff ..).mp (by assumption),n⟩
    · cases h
  · rintro ⟨r,a,b,c⟩
    exact ⟨r,a.2.1,by rw [if_pos ((fair_iff ..).mpr b)];exact (available_iff ..).mpr ⟨r,a,c⟩⟩

theorem noReuse {v s u t ask ts n} (h : run v s u t ask ts=some n)
    {x y : Line} (a : x ∈ receipts ts t) (b : y ∈ receipts ts t) (same : x.uid=y.uid) :
    x=y := by
  obtain ⟨_,_,g,_⟩ := (result ..).mp h
  exact Trace.unique_id g.2.2.1 (List.mem_filter.mp a).1 (List.mem_filter.mp b).1 same

theorem pieces {v s u t ask ts n} (h : run v s u t ask ts=some n) :
    n + sum (fun z => paid ts t z.who) v.parts ≤ v.header.debt.units ∧
      ∀ z ∈ v.parts, paid ts t z.who ≤ z.face := by
  obtain ⟨r,a,_,b⟩ := (result ..).mp h
  exact ⟨limit ((available_iff ..).mpr ⟨r,a,b⟩),a.2.2.2.2⟩

end Dogma.Personal.Team.Book.Account
