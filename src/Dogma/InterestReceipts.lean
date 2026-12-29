import Dogma.CessionLoanStatement
import Dogma.InterestBonds




set_option autoImplicit false
namespace Dogma.Cession.Exchange.Bank.Receipts
open Bilateral.History (atIssue Origin origin_iff)
open Interest.Bonds (Period Pair Due)

structure Book where
  x : File
  u : Review
  t : Moment
  seen : Moment
  ps : Entries
  s : Statement





structure Finance where
  loan : Bilateral.History.DealFile
  terms : Interest.Relation
  bank : Person
  certified : Evidence
  known : Moment
  expected : Right
  relied : Evidence
  closed : Option Moment
  interest : Key
  last : Nat
  rate : Nat
  divisor : Nat
  deriving Repr, DecidableEq

def history (b : Book) (f : Finance) :=
  Trace.snapshot b.s.entries f.loan.issue.deal b.t


def receipts (b : Book) (f : Finance) : Entries :=
  (history b f).filter fun e => e.what.forKey == f.interest

theorem receipt_iff (b f e) : e ∈ receipts b f ↔
    e ∈ b.s.entries ∧ e.deal = f.loan.issue.deal ∧ e.time.through b.t = true ∧
    e.what.forKey = f.interest := by
  simp [receipts,history,Trace.snapshot,List.mem_filter,and_assoc]



def repayments (b : Book) (f : Finance) :=
  (history b f).filter fun e => e.uid != f.loan.issue.uid &&
    e.what.forKey == f.terms.bond.key && decide (e.time.day ≤ f.last)

theorem repayment_iff (b f e) : e ∈ repayments b f ↔
    e ∈ history b f ∧ e.uid ≠ f.loan.issue.uid ∧
    e.what.forKey = f.terms.bond.key ∧ e.time.day ≤ f.last := by
  simp [repayments,List.mem_filter,and_assoc]

def period (b : Book) (f : Finance) : Period :=
  ⟨⟨.agreementPreferred,.receipt,.fixedLast⟩,
   ⟨f.terms,⟨0,0,f.terms.bond.units,0,0,0⟩,none,none,repayments b f⟩,
   ⟨f.loan.issue.time.day,f.last+1,f.last+1⟩,.agreed f.rate,f.divisor,f.last,f.interest⟩

def noCurve : Interest.Schedule := fun _ => none

def funded (b : Book) (f : Finance) :=
  atIssue .exactAmount f.loan b.t == some f.terms.bond &&
  f.terms.purpose == .loan && f.terms.bond.creditor == f.bank && f.certified == .yes &&
  f.loan.issue.time.through f.known && f.known.through b.seen &&
  f.expected == b.x.right && f.relied == .yes &&
  f.closed.any (fun d => b.t.through d && d.through b.seen) &&
  decide (f.loan.issue.time.day ≤ f.last) &&
  decide (f.loan.issue ∈ history b f) && Trace.ordered (history b f) &&
  (history b f).all (fun e => e == f.loan.issue ||
    (f.loan.issue.time.earlier e.time &&
      (f.terms.bond.direct e || e.what.forKey == f.interest))) &&
  decide (volume f.terms.bond b.t b.s.entries ≤ f.terms.bond.units)

def Funded (b : Book) (f : Finance) :=
  Origin .exactAmount f.loan b.t f.terms.bond ∧
  f.terms.purpose = .loan ∧ f.terms.bond.creditor = f.bank ∧ f.certified = .yes ∧
  f.loan.issue.time.through f.known = true ∧ f.known.through b.seen = true ∧
  f.expected = b.x.right ∧ f.relied = .yes ∧
  (∃ d, f.closed = some d ∧ b.t.through d = true ∧ d.through b.seen = true) ∧
  f.loan.issue.time.day ≤ f.last ∧
  f.loan.issue ∈ history b f ∧ Trace.Admissible (history b f) ∧
  (∀ e ∈ history b f, e = f.loan.issue ∨
    f.loan.issue.time.earlier e.time = true ∧
      (Qualifies f.terms.bond e ∨ e.what.forKey = f.interest)) ∧
  volume f.terms.bond b.t b.s.entries ≤ f.terms.bond.units

theorem funded_iff (b f) : funded b f = true ↔ Funded b f := by
  cases k : f.closed <;>
    simp [funded,Funded,origin_iff,k,Option.any,Trace.ordered_iff,List.all_eq_true,
      direct_iff,and_assoc]

def event (n : Need) := n.account.receipt

def extra (f : Finance) (q : Pair) (n : Need) :=
  n.account.loan == f.loan && n.account.interest == f.interest &&
  n.account.ceiling == q.charge.units && f.known.through n.available &&
  decide (f.last < (event n).time.day) && q.charge.direct (event n)

def Extra (f : Finance) (q : Pair) (n : Need) :=
  n.account.loan = f.loan ∧ n.account.interest = f.interest ∧
  n.account.ceiling = q.charge.units ∧ f.known.through n.available = true ∧
  f.last < (event n).time.day ∧ Qualifies q.charge (event n)

theorem extra_iff (f q n) : extra f q n = true ↔ Extra f q n := by
  simp [extra,Extra,direct_iff,and_assoc]



def gross (b : Book) (f : Finance) :=
  Return.sum (fun e => e.what.units) (receipts b f)

def supplement (b : Book) (f : Finance) (ns : List Need) (q : Pair) :=
  funded b f && !ns.isEmpty && ns.map event == receipts b f &&
  ns.all (extra f q) && decide (gross b f ≤ q.charge.units) &&
  b.ps.all (fun e => decide (e ∈ b.s.entries)) &&
  Many.distinct (b.s.entries.map Item.uid)

def Supplement (b : Book) (f : Finance) (ns : List Need) (q : Pair) :=
  Funded b f ∧ ns ≠ [] ∧ ns.map event = receipts b f ∧
  (∀ n ∈ ns, Extra f q n) ∧ gross b f ≤ q.charge.units ∧
  (∀ e ∈ b.ps, e ∈ b.s.entries) ∧ Many.Distinct (b.s.entries.map Item.uid)

theorem supplement_iff (b f ns q) : supplement b f ns q = true ↔ Supplement b f ns q := by
  cases ns <;> simp [List.isEmpty,supplement,Supplement,funded_iff,List.all_eq_true,extra_iff,
    Many.distinct_iff,and_assoc]

def Additional (b : Book) (f : Finance) (ns : List Need) (q : Pair) :=
  Due (period b f) noCurve q ∧ Supplement b f ns q

theorem capital_link {b f ns q} (h : Additional b f ns q) :
    q.charge.basis = .derived f.terms.bond.key ∧ q.charge.source = f.terms.bond.key ∧
    q.charge.deal = f.loan.issue.deal ∧ q.charge.key = f.interest ∧
    q.charge.creditor = f.bank ∧ f.terms.bond.key ≠ f.interest ∧
    Interest.Positive .agreementPreferred f.terms ∧
    (f.terms.law = .includeFee ∨ f.terms.contract = .includeFee) ∧
    0 < q.capital.units ∧ 0 < q.charge.units := by
  obtain ⟨⟨_,_,_,_,pay,_,_,cut,a,d,rfl⟩,⟨o,_,bank,_⟩,_⟩ := h
  have pd : f.terms.bond.deal = f.loan.issue.deal := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,w⟩ := o
    rw [w]
  have pos : Interest.Positive .agreementPreferred f.terms := pay.1
  refine ⟨rfl,rfl,pd,rfl,bank,Ne.symm cut.2.1,pos,?_,a,d⟩
  rcases pos.2.2.2.2.2.2 with l|c|other
  · exact .inl l
  · exact .inr c
  · exact False.elim other.2.2.2

theorem exact_rows {b f ns q} (h : Additional b f ns q) (e : Item Delivery) :
    (∃ n ∈ ns, event n = e) ↔
    e ∈ b.s.entries ∧ e.deal = f.loan.issue.deal ∧ e.time.through b.t = true ∧
    e.what.forKey = f.interest := by
  rw [← List.mem_map, h.2.2.2.1,receipt_iff]

theorem unique {es : Entries} (un : Many.Distinct (es.map Item.uid))
    {e p : Item Delivery} (i : e ∈ es) (j : p ∈ es) (k : e.uid = p.uid) : e = p := by
  induction es with
  | nil => cases i
  | cons x xs ih =>
    cases un with
    | cons fresh tail =>
      rcases List.mem_cons.mp i with ei|ei <;> rcases List.mem_cons.mp j with pj|pj
      · exact ei.trans pj.symm
      · exact False.elim (fresh (List.mem_map.mpr ⟨_,pj,k.symm.trans (congrArg Item.uid ei)⟩))
      · exact False.elim (fresh (List.mem_map.mpr ⟨_,ei,k.trans (congrArg Item.uid pj)⟩))
      · exact ih tail ei pj


theorem no_switch {b f ns q} (h : Additional b f ns q) {n : Need} (i : n ∈ ns)
    {e : Item Delivery} (j : e ∈ b.s.entries) (id : e.uid = (event n).uid) : e = event n := by
  have k := ((exact_rows h _).mp ⟨n,i,rfl⟩).1
  exact unique h.2.2.2.2.2.2.2 j k id

end Dogma.Cession.Exchange.Bank.Receipts
