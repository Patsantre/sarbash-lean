import Dogma.BankSwitch
import Dogma.ClosedAccount


set_option autoImplicit false
namespace Dogma.Venue.Bank.Prior
open Redress.ForcedUse.Bank (Letter)

structure Attempt where
  account : Service
  transfer : Item Posting
  currency : Key
  issue : Key
  knewOld : Option Moment
  knowsChange : Option Bool
  message : Option (Item Letter)
  deriving Repr, DecidableEq

def toOld (x : Attempt) (zero event : Bool) : FailedReturn :=
  ⟨x.account,x.transfer,x.issue,zero,event,x.knowsChange.getD true⟩

def addressed (m : Move) (s : Switch) (x : Attempt) (l : Item Letter) :=
  l.deal==m.before.claim.deal && l.what.key==m.before.claim.key &&
    l.what.owner==m.before.claim.creditor && l.what.toParty==m.before.claim.debtor &&
    l.what.bank==s.opened.what.institution && l.what.account==s.opened.what.clientAccount &&
    l.what.sent.through l.time && l.uid != x.transfer.uid && l.uid != s.opened.uid &&
    l.uid != s.closed.uid

def history (m : Move) (s : Switch) (x : Attempt) :=
  x.knowsChange==some false && x.knewOld.any (fun d => d.earlier s.closed.time) &&
    m.notified==x.message.map Item.time &&
    x.message.all (fun l => addressed m s x l && x.transfer.time.earlier l.time) &&
    m.before.claim.object==.money x.currency && decide (x.transfer.what.amount≤m.before.claim.units)

def History (m : Move) (s : Switch) (x : Attempt) :=
  x.knowsChange=some false ∧
    (∃ d,x.knewOld=some d ∧ d.earlier s.closed.time=true) ∧
    m.notified=x.message.map Item.time ∧
    (∀ l,x.message=some l → addressed m s x l=true ∧ x.transfer.time.earlier l.time=true) ∧
    m.before.claim.object=.money x.currency ∧ x.transfer.what.amount≤m.before.claim.units

theorem history_iff (m s x) : history m s x=true ↔ History m s x := by
  cases k : x.knewOld <;> cases n : x.message <;>
    simp [history,History,k,n,Option.any,Option.all,and_assoc]

def eligible (m : Move) (t : Moment) (e : Extra) (s : Switch) (x : Attempt) :=
  history m s x && channel m t e (toOld x false false) s

def Route (m : Move) (t : Moment) (e : Extra) (s : Switch) (x : Attempt) :=
  History m s x ∧ Channel m t e (toOld x false false) s

theorem admissible (m t e s x) : eligible m t e s x=true ↔ Route m t e s x := by
  rw [eligible,Bool.and_eq_true,history_iff,channel_iff,Route]

def outlay (m : Move) (t : Moment) (e : Extra) (s : Switch) (x : Attempt) :=
  if history m s x then expense m t e (toOld x false false) s else none

theorem outlay_iff (m t e s x a b n) : outlay m t e s x=some (a,b,n) ↔
    Route m t e s x ∧ e.dueToChange=true ∧ 0<n ∧ e.baseCost+n=e.totalCost ∧
    m.movedBy=a ∧ e.paidBy=b := by
  cases h : history m s x
  · have k := (not_congr (history_iff m s x)).mp (by simp [h])
    simp [outlay,h,Route,k]
  · simp [outlay,h,expense_iff,Route,(history_iff ..).mp h]

theorem sameCost (m t e s x a b n v) (ok : outlay m t e s x=some (a,b,n))
    (q : Moved v m t) : cost v m t e=some (a,b,n) := by
  obtain ⟨⟨_,_,_,_,_,p⟩,k⟩ := (outlay_iff ..).mp ok
  exact (cost_iff ..).mpr ⟨q,p,k⟩

theorem notice (m t e s x d) (f : Route m t e s x) (h : m.notified=some d) :
    x.knowsChange=some false ∧ x.transfer.time.earlier d=true := by
  rw [f.1.2.2.1] at h
  cases n : x.message with
  | none => simp [n] at h
  | some l =>
    simp [n] at h
    exact ⟨f.1.1,h ▸ (f.1.2.2.2.1 l n).2⟩

theorem target (m t e s x) (r : Route m t e s x) :
    x.transfer.what.toBank=s.closed.what.institution ∧
    x.transfer.what.toAccount=s.closed.what.clientAccount ∧
    x.transfer.what.toAccount≠s.closed.what.bankAccount ∧
    s.opened.what.institution≠s.closed.what.institution ∧
    x.transfer.what.payer=m.before.claim.debtor ∧
    x.transfer.what.beneficiary=m.before.claim.creditor := by
  obtain ⟨_,_,u,a,c,f,_⟩ := twoAccounts _ _ _ _ _ r.2
  obtain ⟨y,d,p,b⟩ := atRisk _ _ _ _ _ r.2
  obtain ⟨_,_,_,_,_,_,_,_,q,_⟩ := r.2.1
  rw [q]
  exact ⟨u,a,c,f,p.trans d,b.trans y⟩
end Dogma.Venue.Bank.Prior
