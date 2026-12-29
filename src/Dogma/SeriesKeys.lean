import Dogma.SeriesLedgerPath
import Dogma.ReadingReserved
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates

def preserved (i : Calendar.Input) (n : EventId) :=
  let r := i.source.input.story.rules
  (r.reimbursements.all fun m => m.payment != n && m.source != n) &&
    decide (n ∉ Pathway.linked r.link) && decide (n ∉ Pathway.mentioned (Calendar.ledger i)) &&
    i.source.payouts.all (fun m => m.id != n && m.source != n && m.settledBy != n) &&
    i.source.documents.all (fun m => m.filing.source != n) &&
    i.source.base.offers.all (fun m => m.source != n) &&
    i.offers.all (fun m => m.item.source != n) &&
    i.file.discharge != n && i.file.costs.all (fun m => m.source != n)

def Unused (i : Calendar.Input) (n : EventId) :=
  let r := i.source.input.story.rules
  (∀ m ∈ r.reimbursements, m.payment≠n ∧ m.source≠n) ∧
  (∀ x, r.link=some x → x.call≠n ∧ x.policy≠n ∧ x.primary≠some n) ∧
  (∀ e ∈ Calendar.ledger i, n ∉ Pathway.inside e.fact) ∧
  (∀ m ∈ i.source.payouts, m.id≠n ∧ m.source≠n ∧ m.settledBy≠n) ∧
  (∀ m ∈ i.source.documents, m.filing.source≠n) ∧
  (∀ m ∈ i.source.base.offers, m.source≠n) ∧
  (∀ m ∈ i.offers, m.item.source≠n) ∧
  i.file.discharge≠n ∧ ∀ m ∈ i.file.costs, m.source≠n

theorem preserved_iff (i n) : preserved i n=true ↔ Unused i n := by
  simp only [preserved,Unused,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,decide_eq_true_eq,
    Pathway.Cash.linked_iff,Pathway.Cash.mentioned_iff,
    not_exists,not_and,not_or,and_assoc]

theorem sharedReservation (i : Calendar.Input) (n) (z : Integrated.Report)
    (same : z.history=Calendar.ledger i) (clean : Unused i n)
    (new_ : ∀ e ∈ Calendar.ledger i, n≠e.id) :
    n ∉ Pathway.reserved i.source z := by
  obtain ⟨a,b,c,_⟩ := clean
  intro old
  rw [Pathway.Cash.prior_iff,same] at old
  rcases old with ⟨e,k,h⟩|⟨m,k,h⟩|⟨m,k,h⟩|⟨x,k,h⟩|⟨e,k,h⟩
  · exact new_ _ k h.symm
  · exact (a _ k).1 h
  · exact (a _ k).2 h
  · obtain ⟨f,g,j⟩ := b _ k
    exact h.elim f (fun q => q.elim g j)
  · exact c _ k h

end Dogma.Repeat.Slice.Resolution.Next
