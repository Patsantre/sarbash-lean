import Dogma.ReadingReceipt
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Repeat.Pathway.Cash
open Life Life.Ledger Mixed Revision Integrated Common

theorem original (z s e) (h : extract z s=.ok e) :
    e.claim.debtor=e.obligation.debtor ∧ e.claim.holder=e.obligation.surety ∧
    e.second.debt=e.obligation.paid.debt ∧ e.second.id=s.source ∧
    e.claim.source=e.second.id ∧ before e.obligation.paid e.second=true := by
  simp only [extract,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rename_i a b
  simp at a b
  exact ⟨a.1.1.1.1,a.1.1.1.2,a.1.1.2,a.1.2,a.2,b.1⟩

theorem opening (i s b) (ok : start i s=some b) :
    let e := b.history.e
    b.history.file.receipts=[] ∧ e.claim.debtor=e.obligation.debtor ∧
    e.claim.holder=e.obligation.surety ∧ e.second.debt=e.obligation.paid.debt ∧
    e.second.id=s.source ∧ e.claim.source=e.second.id ∧ before e.obligation.paid e.second=true := by
  obtain ⟨z,e,_,_,hit,empty,rfl⟩ := (start_iff ..).mp ok
  refine ⟨?_,original z s e hit⟩
  simp only [emptyStart,Bool.and_eq_true] at empty
  have h := empty.1.1.1.1.1.2
  cases j : (collect z s e).file.receipts <;> simp [j,List.isEmpty] at h ⊢

variable {i : Integrated.Request} {s : Supplement} {t : Moment} {q : Plan}
  {rs : List Step} {d : Dossier}
theorem inBook (ok : examine i s t q rs=some d)
    (w p z) (run : ⟨w,p,.ok z⟩ ∈ d.versions) :
    z.h.file.receipts=rows d.basis rs ∧ ∀ u, u ∈ z.h.file.receipts ↔
      ∃ r ∈ rs, ∃ a, BoundTo d.basis r a u := by
  have f := ((success_iff ok _ _ _).mp run).2.2
  have a := (opening i s d.basis ((inspect_iff ..).mp ok).2.1).1
  have h := rowTape f rfl
  change _ = d.basis.history.file.receipts ++ _ at h
  rw [a,List.nil_append] at h
  exact ⟨h,fun u => h.symm ▸ receipt_iff f u⟩

theorem receiptFor (ok : examine i s t q rs=some d)
    (w p z) (run : ⟨w,p,.ok z⟩ ∈ d.versions) (u) (got : u ∈ z.h.file.receipts) :
    let e := d.basis.history.e
    u.mark.source=s.source ∧ u.mark.payment=u.event.id ∧
    u.event.debt=e.obligation.paid.debt ∧ 0<u.amount ∧
    ((u.mark.path=.refund ∧ u.event.fact=.paid d.basis.history.file.creditor
       e.obligation.surety e.obligation.debtor u.amount) ∨
     (u.mark.path=.repeatRegress ∧ u.event.fact=.paid e.obligation.debtor
       e.obligation.surety e.obligation.debtor u.amount)) := by
  obtain ⟨_,a,b,c,l,m,_⟩ := opening i s d.basis ((inspect_iff ..).mp ok).2.1
  obtain ⟨r,_,j,_,_,_,pos,_,rfl⟩ := ((inBook ok _ _ _ run).2 u).mp got
  refine ⟨m.trans l,rfl,c,pos,?_⟩
  cases j <;> simp [path,liable,a,b]
end Dogma.Repeat.Pathway.Cash
