import Dogma.CreditorTrials
import Dogma.InterestLedger
import Dogma.CessionDelay
import Dogma.CashObligation
set_option autoImplicit false
namespace Dogma.Redress.ForcedUse
open Delay

inductive Exemption where | status | impossible deriving Repr, DecidableEq

def free (v : Exemption) (c : Calendar) (n : Nat) (t : Moment) :=
  Foreign.cashBond c.debt && creditor c n t && (v==Exemption.status || prevents c n t)
def use (v : Exemption) (c : Calendar) (n : Nat) (t : Moment) :=
  Foreign.cashBond c.debt && openAt c n t && !free v c n t
def sanction (c : Calendar) (n : Nat) (t : Moment) (ground : Bool) :=
  Foreign.cashBond c.debt && lateDebt c n t && ground

theorem feeExempt (v c n t) : free v c n t=true ↔
    c.debt.conduct=.doAct ∧ (∃ k, c.debt.object=.money k) ∧ creditor c n t=true ∧
    (v=.status ∨ prevents c n t=true) := by
  simp [free,Foreign.cashBond_iff,and_assoc]
theorem reason (c n t) :
    (free .status c n t=true ∧ free .impossible c n t=false) ↔
    Foreign.cashBond c.debt=true ∧ creditor c n t=true ∧ prevents c n t=false := by
  cases k : Foreign.cashBond c.debt <;> cases m : creditor c n t <;> simp [free,k,m]

theorem stopped (c n t) (p : prevents c n t=true) (v b) :
    sanction c n t b=false ∧ use v c n t=false := by
  obtain ⟨d,z⟩ := excludes c n t p
  cases o : openAt c n t <;> simp [sanction,d,use,o]
  simp [free,z o,p]

theorem hold (c n t h) (p : paused c n t=true) : sanction c n t h=false := by
  simp [sanction,lateDebt,late,p]



def amount (v : Exemption) (c : Calendar) (t : Moment) :=
  ((List.range c.debt.units).filter (fun i => use v c i t)).length

def capital (v : Exemption) (c : Calendar) (stamp : Nat → Moment) : Interest.Schedule :=
  fun d => some (amount v c (stamp d))



def dates (stamp : Nat → Moment) : Nat → Nat → Bool
  | _,0 => true
  | d,n+1 => (stamp d).day == d && dates stamp (d+1) n

theorem dayByDay (stamp : Nat → Moment) (d n : Nat) :
    dates stamp d n=true ↔ ∀ j, d≤j → j<d+n → (stamp j).day=j := by
  induction n generalizing d with
  | zero => simp [dates]; intros; omega
  | succ n ih =>
    simp only [dates,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨h,later⟩ j lo hi
      by_cases a : j=d
      · simpa [a] using h
      · exact later j (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega),fun j lo hi => h j (by omega) (by omega)⟩

def charge (v : Exemption) (c : Calendar) (stamp : Nat → Moment) (r : Interest.Relation)
    (s : Interest.Scope) (curve : Interest.Schedule) (d days : Nat) :=
  if dates stamp d days && c.debt==r.bond && Interest.liable (Interest.title s r) then
    Interest.accrue (capital v c stamp) curve d days else none

theorem charge_iff (v c stamp r s curve d days n) :
    charge v c stamp r s curve d days=some n ↔
    (∀ j, d≤j → j<d+days → (stamp j).day=j) ∧ c.debt=r.bond ∧
    Interest.Positive s r ∧ Interest.InterestDue (capital v c stamp) curve d days n := by
  unfold charge
  rw [Defects.if_result,Interest.accrue_iff]
  simp [Interest.title_iff,dayByDay,and_assoc]

theorem same (v : Exemption) (c : Calendar) (t : Moment) (gs : List Span)
    (h : ∀ g, g ∈ gs ↔ g ∈ c.barriers) :
    amount v {c with barriers:=gs} t=amount v c t := by
  have eq (p : Span → Bool) : gs.any p=c.barriers.any p := by
    have iff : (gs.any p=true ↔ c.barriers.any p=true) := by simp [List.any_eq_true,h]
    cases e : gs.any p <;> cases f : c.barriers.any p <;> simp [e,f] at iff ⊢
  simp only [amount,use,free,creditor,prevents,openAt,eq]

def former (c : Calendar) (g : Span) : Cession.Defence.Delay :=
  ⟨c.debt.key,c.debt.debtor,c.debt.creditor,c.due,g.start,some g.finish,none,
   true,g.prevents,true,Foreign.cashBond c.debt⟩

theorem objection (c : Calendar) (g : Span) (n t) (hg : c.barriers=[g])
    (h : affects c.debt n g=true) (o : openAt c n t=true) (p : c.due.earlier t=true) :
    Cession.Defence.free .interest (former c g) t=true ↔ free .impossible c n t=true := by
  have id : g.finish.through t=false ↔ t.earlier g.finish=true := by
    rw [← Bool.not_eq_true]
    simp only [Moment.through_iff,Moment.before_iff]; omega
  simp [Cession.Defence.free_iff,Cession.Defence.Causal,former,free,creditor,prevents,
    hg,h,o,p,id,ongoing,and_assoc,and_left_comm,and_comm]
end Dogma.Redress.ForcedUse
