import FixFilingLegacy
import FixFilingPersistence




set_option autoImplicit false
namespace Revision.FilingReview
open Life Life.Ledger Mixed

structure Accrual where
  debt : DebtId
  source : EventId
  holder : Person
  against : Person
  amount : Money
  proofRows : List Receipt
  deriving Repr, DecidableEq

def regressOnly (rs : List Receipt) := rs.filter fun r => r.mark.path == .repeatRegress



def Audit.fullBefore (a : Audit) (j : EventId) (d : Day) (o : Nat) : Option Accrual :=
  let terms := a.answer.principal.h.terms
  if d > a.answer.principal.h.asOf then none
  else match a.answer.review j .repeatRegress with
    | .title c _ =>
      let rows := regressOnly (preceding d o (fromSource j a.money))
      if c.limit > 0 && totalPaid rows == c.limit
      then some ⟨terms.debt,j,c.debtor,terms.creditor,c.limit,rows⟩
      else none
    | _ => none

variable {i : Input} {a : Audit} {fs : List Filing} {j : EventId}
  {d : Day} {o : Nat} {x : Accrual}

theorem full_before_iff (ok : run i fs = .ok a) :
    a.fullBefore j d o = some x ↔
      d ≤ i.story.raw.asOf ∧ ∃ c t, a.answer.review j .repeatRegress = .title c t ∧
        0 < c.limit ∧ totalPaid (regressOnly (prior i j d o)) = c.limit ∧
        x = ⟨i.story.raw.terms.debt,j,c.debtor,i.story.raw.terms.creditor,c.limit,
          regressOnly (prior i j d o)⟩ := by
  have ev := (run_iff.mp ok).1
  have money : a.money = payments i := congrArg Audit.money (run_iff.mp ok).2
  have terms : a.answer.principal.h.terms = i.story.raw.terms := by
    rw [← ((Timeline.prepare_iff ..).mp
      ((Model.graph ..).mp (accepted ev).1).prepared).2.2];rfl
  rw [Audit.fullBefore,money,terms,same_day ev]
  by_cases day : d ≤ i.story.raw.asOf
  · cases a.answer.review j .repeatRegress <;> simp [Nat.not_lt.mpr day,day,prior]
    simp [and_assoc,eq_comm]
  · simp [day,Nat.lt_of_not_le day]

theorem full_before_paid (ok : run i fs = .ok a) (w : a.fullBefore j d o = some x) :
    x.source = j ∧ 0 < x.amount ∧ x.amount = a.answer.principal.book.cost j .excess ∧
    x.amount = (a.report j).received ∧
    (a.report j).effect .journal .receipt1238 = .accrued x.holder x.against x.amount ∧
    ∀ r ∈ x.proofRows, r ∈ payments i ∧ r.mark.source = j ∧
      r.mark.path = .repeatRegress ∧ earlier d o r.event = true := by
  obtain ⟨_,c,t,title,pos,amount,rfl⟩ := (full_before_iff ok).mp w
  obtain ⟨pick,_,_,cost,_,_,_⟩ := title_account ok title
  have ev := (run_iff.mp ok).1
  have upper : (a.report j).received ≤ c.limit := by
    rw [received_when_chosen ok pick,cost]; exact no_overpayment ev j
  have lower : c.limit ≤ (a.report j).received := by
    rw [received_when_chosen ok pick,← (account ev j).1,← amount]
    exact Nat.le_trans (total_filter_le ..) (total_filter_le ..)
  have full := Nat.le_antisymm lower upper
  refine ⟨rfl,pos,cost,full,?_,?_⟩
  · apply receipt_iff.mpr
    have terms : a.answer.principal.h.terms = i.story.raw.terms := by
      rw [← ((Timeline.prepare_iff ..).mp
        ((Model.graph ..).mp (accepted ev).1).prepared).2.2];rfl
    exact ⟨c,t,title,rfl,congrArg Terms.creditor terms.symm,rfl,
      by rw [← full];exact pos,full.symm⟩
  · intro r mem
    obtain ⟨early,path⟩ := List.mem_filter.mp mem
    obtain ⟨actual,id,time⟩ := mem_prior.mp early
    exact ⟨actual,id,(beq_iff_eq ..).mp path,earlier_iff.mpr time⟩

theorem link_independent (i : Input) (z : Answer) (fs gs : List Filing)
    (j : EventId) (d : Day) (o : Nat) :
    (audit i z fs).fullBefore j d o = (audit i z gs).fullBefore j d o := rfl

end Revision.FilingReview
