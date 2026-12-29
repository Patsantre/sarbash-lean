import Dogma.ActualRankUnits







set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.ShareAfterCash
open Refund (Case)
open Pair (outlay regained)

def aggregate (c : Case) (f : Person → Nat) := sum (fun p => f p.who) c.form.parts
def fund (c : Case) := aggregate c (outlay c)
def sent (c : Case) (i : Person) := paid c.returns c.cut i


theorem groupBy (xs : List Part) (ys : List Line) (who : Line → Person)
    (u : EventKeys.Unique (xs.map Part.who)) :
    sum (fun p => total (fun e => who e == p.who) ys) xs =
    total (fun e => decide (who e ∈ xs.map Part.who)) ys := by
  induction ys with
  | nil =>
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases u with
      | add _ t => simpa only [sum,total,Nat.zero_add] using ih t
  | cons e ys ih =>
    simp only [total]
    rw [distribute, indicator _ _ _ u, ih]
    simp only [decide_eq_true_eq]

theorem roster {x : File} (l : Ledger x .all) :
    x.c.form.parts.map Part.who=x.c.form.header.members ∧
    EventKeys.Unique (x.c.form.parts.map Part.who) ∧
    (debt x.c).debtor ∉ x.c.form.header.members :=
  Series.parties ((Series.ledger l.1.2.1).mpr l)

theorem bankEntry {x : File} (l : Ledger x .all) {e} (a : e ∈ events x.c) :
    Posted x.c.form .all x.c.due e := by
  obtain ⟨mem,accepted⟩ := List.mem_filter.mp a
  obtain ⟨orig,cut⟩ := List.mem_filter.mp mem
  exact l.2.2.1.2.2.2.2 e orig cut accepted

theorem bySender {x : File} (l : Ledger x .all) :
    prior x.c + fund x.c = total (fun _ => true) (events x.c) := by
  obtain ⟨names,u,d⟩ := roster l
  unfold fund aggregate prior outlay
  rw [groupBy _ _ (fun e => e.what.delivery.giver) u, names]
  have who (e) (h : e ∈ events x.c) :
      e.what.delivery.giver ∈ (debt x.c).debtor :: x.c.form.header.members :=
    (bankEntry l h).2.2.2.2.2.2.1
  change total _ (events x.c) + total _ (events x.c) = _
  generalize events x.c = es at *
  induction es with
  | nil => rfl
  | cons e es ih =>
    have t := ih fun a m => who a (List.mem_cons_of_mem _ m)
    rcases List.mem_cons.mp (who e (List.mem_cons_self ..)) with eq | mem
    · simp only [total,eq,beq_self_eq_true,if_true,decide_eq_true_eq,if_neg d]
      omega
    · have ne : e.what.delivery.giver ≠ (debt x.c).debtor := by
        intro q
        exact d (q ▸ mem)
      simp only [total,beq_iff_eq,if_neg ne,decide_eq_true_eq,if_pos mem,if_true]
      omega


def creditor (x : File) :=
  if read x.c.form = some .all then ask x [(debt x.c).debtor] else none

theorem bankBalance {x : File} (l : Ledger x .all) :
    left x .all [(debt x.c).debtor] + (prior x.c + fund x.c) = (debt x.c).units := by
  rw [bySender l]
  exact Allocation.fully ((ledger_iff ..).mpr ⟨l,rfl⟩).2 (.inl l.1.2.1)

theorem creditor_iff (x n) : creditor x = some n ↔
    Ledger x .all ∧ n + prior x.c + fund x.c = (debt x.c).units := by
  have h : creditor x = some n ↔
      read x.c.form=some .all ∧ ask x [(debt x.c).debtor]=some n := by
    unfold creditor
    split <;> simp_all
  rw [h,ledger_iff]
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨l,by rw [Nat.add_assoc]; exact bankBalance l⟩
  · rintro ⟨l,g⟩
    rw [Nat.add_assoc] at g
    exact ⟨l,Nat.add_right_cancel (g.trans (bankBalance l).symm)⟩

def timed (c : Case) :=
  decide (c.payer ∈ c.form.header.members) && decide (0 < expense c) &&
  c.settled.through c.cut &&
  (events c).any (fun e => e.time == c.settled &&
    decide (e.what.delivery.giver ∈ c.form.header.members)) &&
  (events c).all (fun e => e.what.delivery.giver == (debt c).debtor ||
    e.time.through c.settled)

def Timed (c : Case) :=
  c.payer ∈ c.form.header.members ∧ 0 < expense c ∧ c.settled.through c.cut=true ∧
  (∃ e ∈ events c, e.time=c.settled ∧ e.what.delivery.giver ∈ c.form.header.members) ∧
  ∀ e ∈ events c, e.what.delivery.giver=(debt c).debtor ∨ e.time.through c.settled=true

theorem timed_iff (c) : timed c=true ↔ Timed c := by
  simp [timed, Timed, List.all_eq_true, List.any_eq_true, and_assoc]



def transfersOk (c : Case) :=
  Trace.ordered (past c.returns c.cut) &&
  EventKeys.disjoint (past c.returns c.cut) (past c.bank c.cut) &&
  EventKeys.disjoint (past c.returns c.cut) (c.signatures.filter fun x => x.time.through c.due) &&
  (receipts c.returns c.cut).all fun e =>
    let j := e.what.delivery.recipient
    decide (j ∈ c.form.header.members) && Refund.back {c with payer:=j} e &&
      (events c).all (fun b => b.time.earlier e.time)

def Transfers (c : Case) :=
  Trace.Admissible (past c.returns c.cut) ∧
  (∀ e ∈ past c.returns c.cut, ∀ b ∈ past c.bank c.cut, e.uid≠b.uid) ∧
  (∀ e ∈ past c.returns c.cut, ∀ y ∈ c.signatures,
    y.time.through c.due=true → e.uid≠y.uid) ∧
  ∀ e ∈ receipts c.returns c.cut,
    e.what.delivery.recipient ∈ c.form.header.members ∧
    Refund.Later {c with payer:=e.what.delivery.recipient} e ∧
    ∀ b ∈ events c, b.time.earlier e.time=true

theorem transfers_iff (c) : transfersOk c=true ↔ Transfers c := by
  have single (k e) : Refund.back k e=true ↔ Refund.Later k e := by
    simp [Refund.back,Refund.Later,and_assoc]
  simp [transfersOk, Transfers, Trace.ordered_iff, EventKeys.disjoint_iff,
    List.all_eq_true,List.mem_filter,single,and_assoc]

theorem refundBalance {x : File} (l : Ledger x .all) (t : Transfers x.c) :
    aggregate x.c (sent x.c) = received x.c ∧
    aggregate x.c (regained x.c) = received x.c := by
  obtain ⟨names,u,_⟩ := roster l
  constructor
  · apply allPaid _ _ u
    intro e m
    have k := (t.2.2.2 e m).2.1
    rw [names, ←k.2.2.2.2.2.2.1]
    exact k.2.2.2.2.2.2.2.1
  · have within (e) (m : e ∈ receipts x.c.returns x.c.cut) :
        e.what.delivery.recipient ∈ x.c.form.header.members := (t.2.2.2 e m).1
    unfold aggregate regained received
    rw [groupBy _ _ (fun e => e.what.delivery.recipient) u,names]
    generalize receipts x.c.returns x.c.cut = es at *
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [total, total, ih (fun a m => within a (List.mem_cons_of_mem _ m))]
      simp [within e (List.mem_cons_self ..)]

end Dogma.Personal.Team.Book.Account.PaymentRanks.ShareAfterCash
