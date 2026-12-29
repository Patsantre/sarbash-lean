import Dogma.BankSwitch
import Dogma.PeriodicPayment



set_option autoImplicit false
namespace Dogma.Venue.Bank

open Maintenance.Periods (Point Wire visible)

def distinctWire (m : Move) (s : Switch) (w : FailedReturn) (p : Item Wire) :=
  p.deal == m.before.claim.deal && p.uid != w.record.uid &&
    p.uid != s.opened.uid && p.uid != s.closed.uid && p.time == p.what.bankTime &&
    w.record.time.earlier p.time

def posted (v : Point) (m : Move) (t : Moment) (e : Extra)
    (w : FailedReturn) (s : Switch) (b : Service) (p : Item Wire) :=
  if documented m t e w s && distinctWire m s w p then
    visible v m.following b p.what t
  else none

theorem posting_iff (v m t e w s b p q) :
    posted v m t e w s b p=some q ↔
      documented m t e w s=true ∧ p.deal=m.before.claim.deal ∧ p.uid≠w.record.uid ∧
        p.uid≠s.opened.uid ∧ p.uid≠s.closed.uid ∧ p.time=p.what.bankTime ∧
        w.record.time.earlier p.time=true ∧ visible v m.following b p.what t=some q := by
  have branch (u : Bool) (x : Option Nat) : (if u then x else none)=some q ↔
      u=true ∧ x=some q := by cases u <;> simp
  rw [posted,branch]
  simp [distinctWire,and_assoc]

theorem twoOperations (v m t e w s b p q) (ok : posted v m t e w s b p=some q) :
    p.uid≠w.record.uid ∧ m.date.earlier p.what.bankTime=true ∧
    (w.record.what.toBank ≠ p.what.book.toBank ∨ w.record.what.toAccount ≠ p.what.book.toAccount) := by
  obtain ⟨d,_,i,_,_,same,later,g⟩ := (posting_iff ..).mp ok
  have z : byChoice m.following b p.what.book=some m.following.claim.creditor := by
    obtain ⟨a,x,n,u,_⟩ := (Maintenance.Periods.visible_iff ..).mp g
    exact (choice_iff ..).mpr ⟨a,x,n,u,rfl⟩
  have earlier := (oldBeforeNew _ _ _ _ _ d).2.2.2.1
  have opened : s.opened.time=m.date := by
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j,_⟩,_⟩ := (documented_iff ..).mp d
    exact j
  rw [opened] at earlier
  rw [same] at later
  exact ⟨i,Moment.trans earlier later,separateAfter _ _ _ _ _ _ _ _ d z⟩

theorem belongs (v m t e w s b p q) (ok : posted v m t e w s b p=some q) :
    p.what.book.toBank=b.institution ∧ p.what.book.toAccount=b.bankAccount ∧
      p.what.clientAccount=b.clientAccount ∧ p.what.book.beneficiary=b.client := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := (posting_iff ..).mp ok
  obtain ⟨_,⟨_,_,_,_,a,c,i,k,_⟩,_,_,j,_⟩ := (Maintenance.Periods.visible_iff ..).mp g
  exact ⟨i,k,j,a.trans c.symm⟩

theorem oneClient (v m t e w s b p q v' t' b' q')
    (r : posted v m t e w s b p=some q) (u : posted v' m t' e w s b' p=some q') :
    b.institution=b'.institution ∧ b.bankAccount=b'.bankAccount ∧ b.clientAccount=b'.clientAccount ∧
    b.client=b'.client := by
  obtain ⟨a,k,n,z⟩ := belongs _ _ _ _ _ _ _ _ _ r
  obtain ⟨d,g,j,h⟩ := belongs _ _ _ _ _ _ _ _ _ u
  exact ⟨a.symm.trans d,k.symm.trans g,n.symm.trans j,z.symm.trans h⟩
end Dogma.Venue.Bank
