import Dogma.CessionPolicyTests
import Dogma.CessionFirstDelivery
import Dogma.Conveyance
set_option autoImplicit false
namespace Dogma.Cession.Turn
open Obligations.ClaimTransfer (AtOld)




def lot (z : Mail.ReceiptLine) : AtOld :=
  {credited:=z.credited,misdirected:=z.unapplied,possibleAssigned:=z.unapplied}

def amount (z : Mail.ReceiptLine) (a : Evidence) : Option Nat :=
  if z.unapplied=0 then some ((lot z).owed .all 0)
  else match a with
    | .yes => some ((lot z).owed .all z.unapplied)
    | .no => some ((lot z).owed .all 0)
    | _ => none

theorem attributed (z a n) : amount z a=some n ↔
    (z.unapplied=0 ∧ n=z.credited) ∨
    (z.unapplied≠0 ∧ ((a=.yes ∧ n=z.credited+z.unapplied) ∨ (a=.no ∧ n=z.credited))) := by
  have q (k) : (lot z).owed .all k=z.credited+k := by
    rw [(Bargains.total ..).1]
    simp [lot,AtOld.forwarded]
  by_cases h : z.unapplied=0 <;> cases a <;> simp [amount,h,q,eq_comm]

structure Report where
  received : Mail.ReceiptLine
  regime : Role
  forward : Option Nat
  deriving DecidableEq, Repr

def account (z : Mail.ReceiptLine) (a : Evidence) (law : Option Departure) :=
  let r := borrowed .collection389a law
  Report.mk z r (if r=.general then amount z a else none)

theorem relevant (z a law n) :
    (account z a law).forward=some n ↔
    (∀ d, law=some d → d.target≠.collection389a) ∧ amount z a=some n := by
  have h := default_iff .collection389a law
  simp at h
  by_cases p : borrowed .collection389a law=.general <;> simp [account,p,← h]

def receipt (f : Policy.Claim) (x : Policy.Tranche) (t : Moment)
    (b : Mail.Box) (p : Item Delivery) : Option Mail.ReceiptLine := do
  let s ← Policy.step f x t f.right.b.units
  guard (s.prior.b.units=0 ∧ p.uid≠x.receipt.uid ∧ p.time.through t=true ∧
    p.what.units≤s.acquired.b.units)
  let e := Policy.eventAt f x f.right.b.units
  Mail.Fiction.onOld f.right e.move e.cause true b p

theorem matter (f x t b p z) : receipt f x t b p=some z ↔
    ∃ s, Policy.step f x t f.right.b.units=some s ∧
    s.prior.b.units=0 ∧ p.uid≠x.receipt.uid ∧ p.time.through t=true ∧
    p.what.units≤s.acquired.b.units ∧
    let e := Policy.eventAt f x f.right.b.units
    Mail.Fiction.onOld f.right e.move e.cause true b p=some z := by
  cases d : Policy.step f x t f.right.b.units <;> simp [receipt,d,guard,and_assoc]

theorem distinct {f x t b p z} (v : receipt f x t b p=some z) :
    z.event=p ∧ z.actualHolder=f.insurer ∧ z.credited+z.balance=f.right.b.units ∧
    z.credited+z.unapplied=p.what.units ∧
    (z.credited=0 ↔ Mail.Fiction.priorLetter b p.time (Policy.eventAt f x f.right.b.units).move=true) ∧
    x.receipt.time.earlier p.time=true ∧
    p.what.giver=f.liable ∧ p.what.recipient=f.victim := by
  obtain ⟨s,q,_,_,_,_,w⟩ := (matter ..).mp v
  obtain ⟨_,_,u,l,c,h,_⟩ := Mail.Fiction.formal w
  obtain ⟨_,_,d,y,_⟩ := (Mail.Fiction.record ..).mp w
  obtain ⟨_,_,_,_,_,_,k,r,_⟩ := (Policy.facts ..).mp ((Policy.step_iff ..).mp q).1
  exact ⟨u,l,c,h,Mail.Fiction.risk w,d,y.2.2.1.1.symm.trans k.symm,y.2.2.1.2.1.symm.trans r.symm⟩
end Dogma.Cession.Turn
