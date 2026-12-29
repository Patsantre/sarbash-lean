import Dogma.BankVenue




set_option autoImplicit false
namespace Dogma.Venue.Bank

def channel (m : Move) (t : Moment) (e : Extra) (w : FailedReturn) (s : Switch) :=
  proof m w s && oldWire m t w && !w.knows && continuous m t &&
    pair m.before.claim m.movedBy e.paidBy

def Channel (m : Move) (t : Moment) (e : Extra) (w : FailedReturn) (s : Switch) :=
  Documents m w s ∧ OldWire m t w ∧ w.knows=false ∧ Continuous m t ∧
    Parties m.before.claim m.movedBy e.paidBy

theorem channel_iff (m t e w s) : channel m t e w s=true ↔ Channel m t e w s := by
  simp [channel,Channel,proof_iff,old_iff,continuous_iff,pair_iff,and_assoc]

theorem allocated (m t e w s) : documented m t e w s=true ↔
    Channel m t e w s ∧ e.addedRisk=true ∧ e.danger=some w.number ∧
    w.noRefund=true ∧ w.insolventCause=true := by
  rw [documented_iff]
  constructor
  · rintro ⟨a,b,c,d,f,g,i,j,k⟩
    exact ⟨⟨a,b,f,g,i⟩,j,k,c,d⟩
  · rintro ⟨⟨a,b,f,g,i⟩,j,k,c,d⟩
    exact ⟨a,b,c,d,f,g,i,j,k⟩

def expense (m : Move) (t : Moment) (e : Extra) (w : FailedReturn) (s : Switch) :=
  if channel m t e w s && e.dueToChange && decide (e.baseCost < e.totalCost) then
    some (m.movedBy,e.paidBy,e.totalCost-e.baseCost) else none

theorem expense_iff (m t e w s a b n) :
    expense m t e w s = some (a,b,n) ↔ Channel m t e w s ∧ e.dueToChange=true ∧
      0 < n ∧ e.baseCost+n = e.totalCost ∧ m.movedBy=a ∧ e.paidBy=b := by
  simp only [expense,Bool.and_eq_true,channel_iff,decide_eq_true_eq]
  split
  · next h =>
    simp only [Bool.and_eq_true,channel_iff,decide_eq_true_eq] at h
    simp [h.1.1,h.1.2]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨by omega,by omega,a,b⟩
    · rintro ⟨_,j,a,b⟩
      exact ⟨a,b,by omega⟩
  · next h =>
    simp only [Bool.and_eq_true,channel_iff,decide_eq_true_eq] at h
    constructor
    · intro u; cases u
    rintro ⟨p,q,i,j,_⟩
    exact h ⟨⟨p,q⟩,by omega⟩

theorem twoAccounts (m t e w s) (ok : Channel m t e w s) :
    m.before.claim = m.following.claim ∧ Foreign.cashBond m.before.claim=true ∧
    w.record.what.toBank = w.atBank.institution ∧
    w.record.what.toAccount=w.atBank.clientAccount ∧
    w.record.what.toAccount≠w.atBank.bankAccount ∧
    s.opened.what.institution≠w.atBank.institution ∧
    s.opened.what.bankAccount≠s.opened.what.clientAccount := by
  obtain ⟨d,⟨_,p,_,_,_,_,_,a,c,_⟩,_,y,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,other,q,_⟩ := d
  have u := monetary _ _ p
  exact ⟨y.1,u.1,a,c,fun h => u.2 (h.symm.trans c),other,(monetary _ _ q).2⟩

theorem atRisk (m t e w s) (ok : Channel m t e w s) :
    m.movedBy = m.before.claim.creditor ∧ e.paidBy = m.before.claim.debtor ∧
    w.record.what.payer=e.paidBy ∧ w.record.what.beneficiary=m.movedBy := by
  obtain ⟨_,⟨_,_,_,a,_,_,_,_,_,_,b,c,_⟩,_,_,d,z⟩ := ok
  rcases z with q|q
  · exact ⟨a,q.2,c.trans q.2.symm,b.trans a.symm⟩
  · exact False.elim (d (a.trans q.2.symm))

theorem payment (v b p k) (ok : byChoice v b p = some k) :
    Foreign.cashBond v.claim = true ∧ p.toAccount = b.bankAccount ∧
    p.toAccount ≠ b.clientAccount ∧ k = v.claim.creditor := by
  obtain ⟨m,⟨_,_,_,_,_,_,_,r,_⟩,_,_,c⟩ := (choice_iff ..).mp ok
  have u := monetary _ _ m
  exact ⟨u.1,r,fun h => u.2 (r.symm.trans h),c.symm⟩

end Dogma.Venue.Bank
