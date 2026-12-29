import Dogma.RestoredAll





set_option autoImplicit false
namespace Dogma.One.History.ReturnLog
open RestoredAll

inductive Purpose where | original | repayment | unclear
  deriving Repr, DecidableEq

structure Row where
  act : Item Delivery
  purpose : Purpose
  deriving Repr, DecidableEq

structure Ledger where
  first : Bond
  second : Bond
  status : Status
  inKind : Option Bool
  since : Moment
  rows : List Row
  cut : Moment
  deriving Repr, DecidableEq

def seen (l : Ledger) := l.rows.filter fun r => r.act.time.through l.cut
def items (l : Ledger) (p : Purpose) :=
  ((seen l).filter fun r => r.purpose == p).map Row.act

theorem member (l p x) : x ∈ items l p ↔
    ∃ r ∈ l.rows, r.act.time.through l.cut = true ∧ r.purpose = p ∧ r.act = x := by
  simp [items,seen,List.mem_map,List.mem_filter,and_assoc]

def file (l : Ledger) : File :=
  ⟨l.first.deal,l.first.debtor,l.first.creditor,l.status,l.inKind,
    items l .original,l.cut⟩

def actor (l : Ledger) (r : Row) :=
  match r.purpose with
  | .original => l.first.direct r.act || l.second.direct r.act
  | .repayment => l.since.through r.act.time &&
      (goods (file l)).any fun x =>
        x.time.earlier r.act.time && (Gain.restore x).direct r.act
  | .unclear => false

def Directed (l : Ledger) (r : Row) : Prop :=
  match r.purpose with
  | .original => Qualifies l.first r.act ∨ Qualifies l.second r.act
  | .repayment => l.since.through r.act.time = true ∧ ∃ x, Given (file l) x ∧
      x.time.earlier r.act.time = true ∧ Qualifies (Gain.restore x) r.act
  | .unclear => False

theorem actor_iff (l r) : actor l r = true ↔ Directed l r := by
  cases h : r.purpose <;> simp [actor,Directed,h,direct_iff,List.any_eq_true,given_iff,and_assoc]

def paid (l : Ledger) (x : Item Delivery) :=
  balance (Gain.restore x) l.cut (items l .repayment)

def safe (l : Ledger) :=
  l.first.key != l.second.key && l.first.deal == l.second.deal &&
  l.first.debtor == l.second.creditor && l.first.creditor == l.second.debtor &&
  l.since.through l.cut && ready (file l) &&
  Trace.ordered ((seen l).map Row.act) && (seen l).all (actor l) &&
  (goods (file l)).all (fun x => (paid l x).extra == 0)

def Admissible (l : Ledger) :=
  l.first.key ≠ l.second.key ∧ l.first.deal = l.second.deal ∧
  l.first.debtor = l.second.creditor ∧ l.first.creditor = l.second.debtor ∧
  l.since.through l.cut = true ∧ Entitled (file l) ∧
  Trace.Admissible ((seen l).map Row.act) ∧ (∀ r ∈ seen l, Directed l r) ∧
  ∀ x, Given (file l) x → volume (Gain.restore x) l.cut (items l .repayment) ≤ x.what.units

theorem safe_iff (l) : safe l = true ↔ Admissible l := by
  simp [safe,Admissible,Trace.ordered_iff,List.all_eq_true,actor_iff,RestoredAll.ready_iff,
    given_iff,paid,balance,Dogma.settle,Gain.restore,Nat.sub_eq_zero_iff_le,and_assoc]

def statement (l : Ledger) : Option (List (Bond × Account)) :=
  if safe l then some ((goods (file l)).map (fun x => (Gain.restore x,paid l x))) else none

def Entry (l : Ledger) (b : Bond) (a : Account) :=
  ∃ bs, statement l = some bs ∧ (b,a) ∈ bs

theorem entry_iff (l b a) :
    Entry l b a ↔ Admissible l ∧ ∃ x, Given (file l) x ∧ Gain.restore x = b ∧
      ∃ n, Received b l.cut (items l .repayment) n ∧ Balances b.units n a := by
  by_cases h : safe l = true
  · simp [Entry,statement,h,←safe_iff,List.mem_map,given_iff,paid,←balance_iff]
    apply exists_congr
    intro x
    by_cases g : Gain.restore x = b <;> simp [g]
  · simp [Entry,statement,h,←safe_iff]

theorem residue (l b a) (h : Entry l b a) :
    a.extra = 0 ∧ a.credited + a.openAmount = b.units ∧
    a.credited = volume b l.cut (items l .repayment) := by
  obtain ⟨u,x,m,rfl,n,r,c,d,_⟩ := (entry_iff ..).mp h
  have bound := u.2.2.2.2.2.2.2.2 x m
  have paidN := (received_iff ..).mpr r
  change a.credited + a.openAmount = x.what.units at c
  exact ⟨by omega,c,by omega⟩

theorem source (l b a) (h : Entry l b a) :
    ∃ r ∈ seen l, r.purpose = .original ∧ r.act.uid = b.source ∧
      b.debtor = r.act.what.recipient ∧ b.creditor = r.act.what.giver ∧
      b.object = r.act.what.object := by
  obtain ⟨_,x,g,rfl,_⟩ := (entry_iff ..).mp h
  obtain ⟨r,m,t,p,rfl⟩ := (member l .original x).mp g.1
  exact ⟨r,List.mem_filter.mpr ⟨m,t⟩,p,rfl,rfl,rfl,rfl⟩

theorem unambiguous {rows : List Row} (h : Trace.Admissible (rows.map Row.act))
    (p q : Row) (a : p ∈ rows) (b : q ∈ rows) (k : p.act.uid=q.act.uid) : p=q := by
  induction rows with
  | nil => cases a
  | cons x xs ih =>
    rw [List.map] at h
    cases h with
    | cons _ _ ht sep =>
      rcases List.mem_cons.mp a with rfl|ha
      · rcases List.mem_cons.mp b with rfl|hb
        · rfl
        · exact False.elim ((sep q.act (List.mem_map.mpr ⟨q,hb,rfl⟩)).1 k)
      · rcases List.mem_cons.mp b with rfl|hb
        · exact False.elim ((sep p.act (List.mem_map.mpr ⟨p,ha,rfl⟩)).1 k.symm)
        · exact ih ht ha hb

theorem neverAgain (l b a r) (h : Entry l b a)
    (m : r ∈ seen l) (p : r.purpose = .repayment) :
    r.act.uid ≠ b.source := by
  obtain ⟨s,n,z,e,_⟩ := source _ _ _ h
  have j := ((entry_iff ..).mp h).1.2.2.2.2.2.2.1
  intro u
  have same := unambiguous j r s m n (u.trans e.symm)
  subst s
  rw [z] at p
  contradiction

end Dogma.One.History.ReturnLog
