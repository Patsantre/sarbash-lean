import Dogma.TeamAllocationLink



set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Refund

structure Case where
  form : Form
  signatures : List Sign
  due : Moment
  settled : Moment
  cut : Moment
  payer : Person
  bank : List Line
  returns : List Line
  weight : Person → Nat

def denominator (c : Case) := sum (fun z => c.weight z.who) c.form.parts
def gross (c : Case) (i : Person) := c.form.header.debt.units*c.weight i
def spent (c : Case) (i : Person) := paid c.returns c.cut i * denominator c
def kept (c : Case) (i : Person) := if i=c.payer then gross c i else 0
def rest (c : Case) (i : Person) := if i=c.payer then 0 else gross c i-spent c i




inductive Posting where
  | legacy
  | allocated (force : Option Form) (sheet : Allocation.Sheet)

def credit (c : Case) : Posting → Option Nat
  | .legacy => run c.form c.signatures c.due c.cut [c.payer] c.bank
  | .allocated force b => Allocation.run c.form c.signatures c.due c.cut [c.payer] c.bank force b

theorem approvedForm (c m n) (h : credit c m=some n) :
    united c.form c.signatures c.due=true := by
  cases m with
  | legacy => obtain ⟨_,w,_,_⟩ := (result ..).mp h;exact w.1
  | allocated force b => obtain ⟨_,w,_,_⟩ := (Allocation.result ..).mp h;exact w.1

def funded (c : Case) (m : Posting) :=
  read c.form == some .all && decide (c.payer ∈ c.form.header.members) &&
  c.settled.through c.cut &&
  credit c m == some 0 &&
  (receipts c.bank c.cut).all fun e =>
    e.time.through c.settled && e.what.delivery.giver == c.payer

theorem funds_iff (c m) : funded c m=true ↔
    read c.form=some .all ∧ c.payer ∈ c.form.header.members ∧
    c.settled.through c.cut=true ∧ credit c m=some 0 ∧
    ∀ e ∈ receipts c.bank c.cut, e.time.through c.settled=true ∧ e.what.delivery.giver=c.payer := by
  simp [funded,List.all_eq_true,and_assoc]

theorem credited (c m) (ok : funded c m=true) :
    total (fun _ => true) (receipts c.bank c.cut) = c.form.header.debt.units := by
  obtain ⟨k,_,_,u,_⟩ := (funds_iff ..).mp ok
  cases m with
  | legacy => simp only [credit] at u;simpa using fully u (.inl k)
  | allocated force b => simp only [credit] at u;simpa using Allocation.fully u (.inl k)

def entire (c : Case) := funded c .legacy

theorem origin (c) : entire c=true ↔
    read c.form=some .all ∧ c.payer ∈ c.form.header.members ∧
    c.settled.through c.cut=true ∧ run c.form c.signatures c.due c.cut [c.payer] c.bank=some 0 ∧
    ∀ e ∈ receipts c.bank c.cut, e.time.through c.settled=true ∧ e.what.delivery.giver=c.payer := by
  exact funds_iff c .legacy

theorem cash (c) (ok : entire c=true) :
    total (fun _ => true) (receipts c.bank c.cut) = c.form.header.debt.units := by
  exact credited c .legacy ok

def back (c : Case) (e : Line) :=
  let x := e.what.delivery
  let b := c.form.header.debt
  c.settled.earlier e.time && e.deal==b.deal && x.forKey==b.key &&
    x.object==b.object && x.recipient==c.payer && x.giver != c.payer &&
    x.giver==e.what.part && decide (x.giver ∈ c.form.header.members) && decide (0<x.units)

def Later (c : Case) (e : Line) :=
  let x := e.what.delivery
  let b := c.form.header.debt
  c.settled.earlier e.time=true ∧ e.deal=b.deal ∧ x.forKey=b.key ∧
    x.object=b.object ∧ x.recipient=c.payer ∧ x.giver≠c.payer ∧
    x.giver=e.what.part ∧ x.giver ∈ c.form.header.members ∧ 0<x.units

def separate (c : Case) :=
  Trace.ordered (past c.returns c.cut) &&
  EventKeys.disjoint (past c.returns c.cut) (past c.bank c.cut) &&
  EventKeys.disjoint (past c.returns c.cut) (c.signatures.filter fun x => x.time.through c.due) &&
  (receipts c.returns c.cut).all (back c)
theorem movement (c) : separate c=true ↔
    Trace.Admissible (past c.returns c.cut) ∧
    (∀ e ∈ past c.returns c.cut, ∀ y ∈ past c.bank c.cut, e.uid≠y.uid) ∧
    (∀ e ∈ past c.returns c.cut, ∀ y ∈ c.signatures,
      y.time.through c.due=true → e.uid≠y.uid) ∧
    ∀ e ∈ receipts c.returns c.cut, Later c e := by
  have k (e) : back c e=true ↔ Later c e := by simp [back,Later,and_assoc]
  simp [separate,Trace.ordered_iff,EventKeys.disjoint_iff,List.all_eq_true,
    List.mem_filter,k,and_assoc]

def approved (c : Case) (m : Posting) :=
  funded c m && separate c && decide (0<denominator c) &&
  c.form.header.members.all (fun i =>
    decide (0<c.weight i ∧ spent c i≤gross c i ∧ (i=c.payer → spent c i=0)))

def portion (c : Case) (m : Posting) (i : Person) :=
  if approved c m && decide (i ∈ c.form.header.members) then
    some (kept c i,rest c i,denominator c) else none

def Balanced (c : Case) (m : Posting) :=
  funded c m=true ∧ separate c=true ∧ 0<denominator c ∧
  ∀ i ∈ c.form.header.members, 0<c.weight i ∧ spent c i≤gross c i ∧ (i=c.payer → spent c i=0)
theorem approved_iff (c m) : approved c m=true ↔ Balanced c m := by
  simp only [approved,Balanced,List.all_eq_true,and_assoc,Bool.and_eq_true,decide_eq_true_eq]

theorem allocation (c m i k r d) : portion c m i=some (k,r,d) ↔
    Balanced c m ∧ i ∈ c.form.header.members ∧ d=denominator c ∧
    (if i=c.payer then k=c.form.header.debt.units*c.weight i ∧ r=0
     else k=0 ∧ r+paid c.returns c.cut i*d=c.form.header.debt.units*c.weight i) := by
  unfold portion
  split
  · rename_i a
    simp only [Bool.and_eq_true,approved_iff,decide_eq_true_eq] at a
    have b := (a.1.2.2.2 i a.2).2.1
    simp only [spent,gross] at b
    simp only [a.1,a.2,true_and,Option.some.injEq,Prod.mk.injEq,kept,rest,gross,spent]
    by_cases p : i=c.payer
    · simp [p,eq_comm,and_assoc,and_left_comm,and_comm]
    · simp only [p,if_false]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,by omega⟩
      · rintro ⟨rfl,rfl,h⟩;exact ⟨rfl,by omega,rfl⟩
  · rename_i h
    simp only [Bool.and_eq_true,approved_iff,decide_eq_true_eq] at h
    constructor
    · intro e;cases e
    · intro g;exact False.elim (h ⟨g.1,g.2.1⟩)

theorem balanceOf (c : Case) (m : Posting) (a : Balanced c m) (i : Person) (h : i ∈ c.form.header.members) :
    kept c i + rest c i + spent c i = gross c i := by
  have w := (a.2.2.2 i h).2
  unfold kept rest
  split
  · rw [w.2 (by assumption)];omega
  · omega

theorem combined (c : Case) (m : Posting) (h : approved c m=true) :
    sum (fun x => kept c x.who) c.form.parts +
    sum (fun x => rest c x.who) c.form.parts +
    total (fun _ => true) (receipts c.returns c.cut) * denominator c =
    total (fun _ => true) (receipts c.bank c.cut) * denominator c := by
  have a := (approved_iff c m).mp h
  obtain ⟨_,_,_,p,_⟩ := (funds_iff ..).mp a.1
  obtain ⟨names,_,_,g,_⟩ := (united_iff ..).mp (approvedForm c m 0 p)
  have uq : EventKeys.Unique (c.form.parts.map Part.who) := by
    rw [names]; have f := g.2.1
    cases f with | add _ t => cases t; assumption
  have within (e) (k : e ∈ receipts c.returns c.cut) : e.what.part ∈ c.form.parts.map Part.who := by
    obtain ⟨_,_,_,_,_,_,u,b,_⟩ := ((movement c).mp a.2.1).2.2.2 e k
    rw [names,←u]; exact b
  rw [←allPaid _ _ uq within,credited c m a.1,←distribute]
  suffices aux : ∀ xs, (∀ z ∈ xs, Part.who z ∈ c.form.header.members) →
      sum (fun x => kept c x.who + rest c x.who) xs +
      sum (fun z => paid c.returns c.cut z.who) xs * denominator c =
      c.form.header.debt.units * sum (fun x => c.weight x.who) xs by
    exact aux _ (fun z k => by rw [←names];exact List.mem_map.mpr ⟨z,k,rfl⟩)
  intro xs h
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have e := balanceOf c m a x.who h.1
    have f := ih h.2
    simp only [spent,gross] at e
    simp only [sum,Nat.add_mul,Nat.mul_add]
    omega


def good (c : Case) := approved c .legacy
def portionOf (c : Case) (i : Person) := portion c .legacy i
def Shares (c : Case) := Balanced c .legacy

theorem fair (c) : good c=true ↔ Shares c := approved_iff c .legacy

theorem distribution (c i k r d) : portionOf c i=some (k,r,d) ↔
    Shares c ∧ i ∈ c.form.header.members ∧ d=denominator c ∧
    (if i=c.payer then k=c.form.header.debt.units*c.weight i ∧ r=0
     else k=0 ∧ r+paid c.returns c.cut i*d=c.form.header.debt.units*c.weight i) := by
  exact allocation c .legacy i k r d

theorem account (c : Case) (a : Shares c) (i : Person) (h : i ∈ c.form.header.members) :
    kept c i + rest c i + spent c i = gross c i := by
  exact balanceOf c .legacy a i h

theorem totalShares (c : Case) (h : good c=true) :
    sum (fun x => kept c x.who) c.form.parts +
    sum (fun x => rest c x.who) c.form.parts +
    total (fun _ => true) (receipts c.returns c.cut) * denominator c =
    total (fun _ => true) (receipts c.bank c.cut) * denominator c := by
  exact combined c .legacy h

end Dogma.Personal.Team.Book.Account.Refund
