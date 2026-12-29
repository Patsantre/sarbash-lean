import Dogma.AccidentalShift
import Dogma.GainMovementAnswer
set_option autoImplicit false
namespace Dogma.Gain.Accident
open One.GainReturn.Movement



structure Intention where
  wire : Key
  thoughtDue : Key
  actor : Person
  addressee : Person
  amount : Nat
  currency : Key
  deriving Repr, DecidableEq

structure Bank where
  proposal : Item Intention
  posting : Pair
  deriving Repr, DecidableEq

def instructed (u : Bank) (t : Moment) :=
  let o:=u.proposal
  let w:=u.posting.debit.wire
  sound u.posting && o.uid != w.uid && o.deal == w.deal && o.time.earlier w.time &&
    w.time.through t && o.what.wire == w.uid && o.what.thoughtDue == w.what.forKey &&
    o.what.actor == w.what.giver && o.what.addressee == w.what.recipient &&
    o.what.amount == w.what.units && o.what.currency == u.posting.debit.currency

def Acted (u : Bank) (t : Moment) :=
  let o:=u.proposal
  let w:=u.posting.debit.wire
  Actual u.posting ∧ o.uid≠w.uid ∧ o.deal=w.deal ∧ o.time.earlier w.time=true ∧
    w.time.through t=true ∧ o.what.wire=w.uid ∧ o.what.thoughtDue=w.what.forKey ∧
    o.what.actor=w.what.giver ∧ o.what.addressee=w.what.recipient ∧
    o.what.amount=w.what.units ∧ o.what.currency=u.posting.debit.currency

theorem instructed_iff (u t) : instructed u t=true ↔ Acted u t := by
  simp only [instructed,Acted,Bool.and_eq_true,actual,bne_iff_ne,beq_iff_eq,and_assoc]

def paid (u : Bank) : Shift :=
  let p:=u.posting
  let w:=p.debit.wire
  ⟨w.uid,w.deal,w.time,u.proposal.uid,some u.proposal.what.thoughtDue,.intendedPayment,p.debit.holder,p.credit.holder,
    .money p.debit.currency,decrease p⟩

inductive Episode where
  | paidBy (u : Bank)
  | mixed (m : Mix)
  deriving Repr, DecidableEq

def observe : Episode → Moment → Option Shift
  | .paidBy u,t => if instructed u t then some (paid u) else none
  | .mixed m,t => mix m t

def Observed : Episode → Moment → Shift → Prop
  | .paidBy u,t,z => Acted u t ∧ z=paid u
  | .mixed m,t,z => Redistributed m t z

theorem observe_iff (e t z) : observe e t=some z ↔ Observed e t z := by
  cases e with
  | paidBy u =>
    simp only [observe,Observed,← instructed_iff]
    cases instructed u t <;> simp [eq_comm]
  | mixed m => exact mix_iff m t z

theorem genuine (e t z) (h : Observed e t z) :
    z.fromOwner≠z.beneficiary ∧ 0<z.amount ∧ z.time.through t=true := by
  cases e with
  | paidBy u =>
    rcases h with ⟨q,rfl⟩
    exact ⟨q.1.2.1,(mirrored _ q.1).2.2.2.1,q.2.2.2.2.1⟩
  | mixed m =>
    have k := parties m t z ((mix_iff ..).mpr h)
    exact ⟨k.1,k.2.1,k.2.2.1⟩

def claim (z : Shift) : Bond :=
  ⟨z.event,z.deal,z.event,.enrichment,z.beneficiary,z.fromOwner,.doAct,z.asset,z.amount⟩

def rightFor (z : Shift) (b : Bond) :=
  b.creditor=z.beneficiary ∧ b.debtor=z.fromOwner ∧ 0<b.units

def absent (z : Shift) (j : Inventory) :=
  j.date == z.time && j.complete == .yes &&
    !j.rights.any (fun b => b.creditor == z.beneficiary &&
      b.debtor == z.fromOwner && decide (0<b.units))

def NoDebt (z : Shift) (j : Inventory) :=
  j.date=z.time ∧ j.complete=.yes ∧ ∀ b∈j.rights, ¬ rightFor z b

theorem absent_iff (z j) : absent z j=true ↔ NoDebt z j := by
  simp only [absent,NoDebt,Bool.and_eq_true,beq_iff_eq,and_assoc,Bool.not_eq_true',
    ← Bool.not_eq_true,List.any_eq_true,not_exists,not_and,decide_eq_true_eq,rightFor]

theorem sameBook (u : Bank) (j) : NoDebt (paid u) j ↔ Absent u.posting j := by
  rw [← absent_iff,← absence]
  rfl

theorem supportedByWire (u : Bank) (t j) (h : Acted u t) (a : NoDebt (paid u) j) :
    recover (One.GainReturn.fact (entry u.posting (some 0)) 0)=some (claim (paid u)) ∧
    (claim (paid u)).units = u.proposal.what.amount ∧
    (claim (paid u)).units = increase u.posting := by
  have b := (sameBook ..).mp a
  have e := mistaken _ _ h.1 b
  have eq := (mirrored _ h.1).2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,amount,_⟩ := h
  exact ⟨e.1,e.2.2.trans amount.symm,eq⟩

end Dogma.Gain.Accident
