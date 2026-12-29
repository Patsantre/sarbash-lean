import Dogma.GiftTimingRights
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 18000
namespace Dogma.Repeat.GiftLedger.Separated.Gross
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost
open ReturnBeforeExpense (Note Cash journal back table basis)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.SurplusMap.Apart.Intact (passes audit passes_iff Check)





def earlier (c : Life.Terms) (b : ReimbursementCost.Book) (r : ReimbursementCost.Payment) (e : Life.Event) :=
  e.id==r.wire.source && e.debt==c.debt && (atEvent e).earlier r.time &&
    decide (0<face c e) && decide (expense b e.id ≤ face c e)

def linked (c : Life.Terms) (es : List Life.Event) (b : ReimbursementCost.Book) :=
  c.original != c.creditor && c.original != c.surety && c.surety != c.creditor &&
  reserves b && distinct Paper.id b.papers && distinct Life.Event.id (es++b.rows.map ReimbursementCost.Payment.actual) &&
  Trace.ordered (timeline es b) && (es.all fun e => toSurety c e != true) &&
  b.rows.all fun r => purpose c r && es.any (earlier c b r) &&
    b.lots.any fun l => coversDebit r.debit l && authorized b r l

def Linked (c : Life.Terms) (es : List Life.Event) (b : ReimbursementCost.Book) :=
  c.original≠c.creditor ∧ c.original≠c.surety ∧ c.surety≠c.creditor ∧
  Reserves b ∧ Unique Paper.id b.papers ∧ Unique Life.Event.id (es++b.rows.map ReimbursementCost.Payment.actual) ∧
  Trace.Admissible (timeline es b) ∧ (∀ e ∈ es, toSurety c e≠true) ∧
  ∀ r ∈ b.rows, Purpose c r ∧
    (∃ e ∈ es, e.id=r.wire.source ∧ e.debt=c.debt ∧ (atEvent e).earlier r.time=true ∧
      0<face c e ∧ expense b e.id ≤ face c e) ∧
    ∃ l ∈ b.lots, Backed r.debit l ∧ Authority b r l

theorem linked_iff (c es b) : linked c es b=true ↔ Linked c es b := by
  simp only [linked,Linked,Trace.ordered_iff,reserves_iff,distinct_iff,Bool.and_eq_true,List.all_eq_true,
    List.any_eq_true,authority_iff,coversDebit,Backed,purpose,Purpose,earlier,
    beq_iff_eq,bne_iff_ne,decide_eq_true_eq,and_assoc]

variable {c : Life.Terms} {es : List Life.Event} {b : ReimbursementCost.Book} {r : ReimbursementCost.Payment}


theorem keepsOld (h : Verified c es b) : Linked c es b := by
  obtain ⟨a,d,e,g,j,k,p,u,rules⟩ := h
  refine ⟨a,d,e,g,j,k,p,u,?_⟩
  intro r m
  obtain ⟨i,⟨x,l,v,z,t,q⟩,a⟩ := rules r m
  refine ⟨i,⟨x,l,v,z,t,?_,Nat.le_trans (expenseBound ..) q⟩,a⟩
  rw [v] at q
  exact Nat.lt_of_lt_of_le i.2.2.2.2.2.2 <| Nat.le_trans
    (single_le (fun y : ReimbursementCost.Payment => y.wire.source) (fun y => y.wire.amount) m) q



theorem exactGap (h : Linked c es b) : Verified c es b ↔
    ∀ r ∈ b.rows, ∃ e ∈ es, Origin c b r e := by
  constructor
  · exact fun k p m => (k.2.2.2.2.2.2.2.2 p m).2.1
  · intro old
    obtain ⟨a,d,e,g,j,k,p,u,rules⟩ := h
    refine ⟨a,d,e,g,j,k,p,u,?_⟩
    intro r m
    exact ⟨(rules r m).1,old r m,(rules r m).2.2⟩

theorem separateSource (h : Linked c es b) (m : r ∈ b.rows) (k : own b r=false) :
    ∃ l ∈ b.lots, Backed r.debit l ∧ spent l.id b.debits ≤ l.amount ∧
      l.owner=r.wire.payer ∧ l.owner≠r.wire.debtor ∧
      ∃ p ∈ b.papers, Mandate r l p ∧ p.kind=.donation := by
  obtain ⟨l,q,z,g⟩ := (h.2.2.2.2.2.2.2.2 r m).2.2
  have diff : l.owner ≠ r.wire.debtor := by
    intro e
    have a : own b r=true := List.any_eq_true.mpr
      ⟨l,q,by rw [Bool.and_eq_true];exact ⟨(beq_iff_eq ..).mpr z.1.symm,(beq_iff_eq ..).mpr e⟩⟩
    rw [k] at a
    contradiction
  rcases g with ⟨_,_,s⟩|⟨_,p,v,w⟩
  · exact (diff s).elim
  obtain ⟨n,o⟩ := w.2.2.2.2.2.2.resolve_left (fun e => diff e.2)
  exact ⟨l,q,z,h.2.2.2.1.2.2.1 _ q,o,diff,p,v,w,n⟩

end Dogma.Repeat.GiftLedger.Separated.Gross
