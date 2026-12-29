import Dogma.TeamWholeForm



set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Whole

def wire (p : Item Delivery) (received : Bool) : Line :=
  ⟨p.uid,p.deal,p.time,⟨0,p.what,received⟩⟩

def fits (v : Form) (u : Moment) (e : Line) :=
  let x := e.what.delivery
  let b := v.header.debt
  e.deal==b.deal && u.earlier e.time && x.forKey==b.key && x.recipient==b.creditor &&
  x.object==b.object && decide (0<x.units) && decide (x.giver ∈ b.debtor::v.header.members)

def Receipt (v : Form) (u : Moment) (e : Line) :=
  let x := e.what.delivery
  let b := v.header.debt
  e.deal=b.deal ∧ u.earlier e.time=true ∧ x.forKey=b.key ∧ x.recipient=b.creditor ∧
  x.object=b.object ∧ 0<x.units ∧ (x.giver ∈ b.debtor::v.header.members)

theorem fits_iff (v u e) : fits v u e=true ↔ Receipt v u e := by
  simp [fits,Receipt,and_assoc]

def ledger (v : Form) (s : List Sign) (u t : Moment) (ts : List Line) :=
  u.through t && Cession.onMoney v.header.debt &&
  Trace.ordered (past ts t) && EventKeys.disjoint (s.filter fun x => x.time.through u) (past ts t) &&
  (receipts ts t).all (fits v u)

def History (v : Form) (s : List Sign) (u t : Moment) (ts : List Line) :=
  u.through t=true ∧ Cession.onMoney v.header.debt=true ∧ Trace.Admissible (past ts t) ∧
  (∀ x ∈ s, x.time.through u=true → ∀ e ∈ ts, e.time.through t=true → x.uid≠e.uid) ∧
  ∀ e ∈ ts, e.time.through t=true → e.what.received=true → Receipt v u e

theorem ledger_iff (v s u t ts) : ledger v s u t ts=true ↔ History v s u t ts := by
  simp [ledger,History,Trace.ordered_iff,EventKeys.disjoint_iff,List.all_eq_true,
    receipts,past,List.mem_filter,fits_iff,and_assoc]

def received (ts t) := total (fun _ => true) (receipts ts t)

def group (v : Form) (ask : List Person) :=
  !(ask==[]) && ask.all (fun i => decide (i ∈ v.header.debt.debtor::v.header.members))

def Selection (v : Form) (ask : List Person) :=
  ask≠[] ∧ ∀ i∈ask, i ∈ v.header.debt.debtor::v.header.members

theorem group_iff (v ask) : group v ask=true ↔ Selection v ask := by
  cases ask <;> simp [group,Selection,List.all_eq_true]

def run (v : Form) (s : List Sign) (u t : Moment) (ask : List Person) (ts : List Line)
    (force : Option Form) :=
  if choice v s u force && read v==some Rule.all && ledger v s u t ts && group v ask &&
      decide (received ts t ≤ v.header.debt.units)
  then some (v.header.debt.units-received ts t)
  else none

theorem result (v s u t ask ts force n) :
    run v s u t ask ts force=some n ↔
    Current v s u force ∧ read v=some Rule.all ∧ History v s u t ts ∧
    Selection v ask ∧ n+received ts t=v.header.debt.units := by
  simp only [run,Bool.and_eq_true,criterion,beq_iff_eq,ledger_iff,group_iff,decide_eq_true_eq]
  split
  · next h =>
    simp only [Bool.and_eq_true,criterion,beq_iff_eq,ledger_iff,group_iff,decide_eq_true_eq] at h
    simp only [Option.some.injEq,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,true_and]
    omega
  · next h =>
    simp only [Bool.and_eq_true,criterion,beq_iff_eq,ledger_iff,group_iff,decide_eq_true_eq] at h
    constructor
    · intro no; contradiction
    rintro ⟨c,r,p,a,b⟩
    exact (h ⟨⟨⟨⟨c,r⟩,p⟩,a⟩,by omega⟩).elim

theorem switch (v s u t ask ts force n) (h : run v s u t ask ts force=some n)
    (others) : run v s u t others ts force=some n ↔ Selection v others := by
  obtain ⟨c,r,p,_,b⟩ := (result ..).mp h
  simp [result,c,r,p,b]

theorem oldAmount (v s u t ask ts force b n)
    (h : Allocation.run v s u t ask ts force b=some n)
    (r : read v=some Rule.all) (c : Current v s u force) :
    run v s u t ask ts force=some n := by
  obtain ⟨k,⟨_,_,a,g,_⟩,⟨_,⟨m,z,x,i,y⟩,_⟩,_⟩ := (Allocation.result ..).mp h
  refine (result ..).mpr ⟨c,r,⟨m,z,x,i,?_⟩,⟨a,g⟩,Allocation.fully h (.inl r)⟩
  intro e he te he'
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,_⟩ := y e he te he'
  exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩

end Dogma.Personal.Team.Book.Account.Whole
