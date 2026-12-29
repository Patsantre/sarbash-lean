import Dogma.AgencyForeign
import Dogma.SecurityReading
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Agency.Other
open Replacement Competition.Selected

def fixed (q : File) := {q with f:={q.f with t:=mapped q.f.t}}

def examine (f : Recipient.File) (q : File) :=
  if gate f q.f.t then some (inspect (fixed q)) else none

def right (f q) := (examine f q).bind (fun x => x.2.1)

theorem issued (f q p) : right f q=some p ↔
    Linked f q.f.t ∧ Benefit.Compatible q.meaning (fixed q).f ∧
    issue q.transition (fixed q).f q.limit q.terms=some p := by
  cases e : gate f q.f.t <;>
    simp [right,examine,←gate_iff,e,inspect,token,Benefit.produced]
  <;> rfl

theorem payment (v f q p t) (d : right f q=some p) :
    q.f.received=true ∧
    p.predecessor=q.f.bond.creditor ∧ p.remaining+q.f.act.what.units=q.f.bond.units ∧
    p.acquired.debtor=q.f.bond.debtor ∧ p.acquired.creditor=q.f.person ∧
    p.acquired.key=q.f.bond.key ∧ p.acquired.units≤q.f.act.what.units ∧
    Recipient.routed v f q.f.t.frame.asDebtor [] t=
      some (settle q.f.bond.units (if q.f.act.time.through t then q.f.act.what.units else 0)) := by
  obtain ⟨a,_,i⟩ := (issued ..).mp d
  obtain ⟨n,h,_,_,_,c,u,k,_⟩ := (issue_iff ..).mp i
  have ex := ((primary ..).mp h).2.1
  have paid := (Foreign.receipt_iff ..).mpr ex
  have step := credited v f _ q.f.received t a paid
  have same : (fixed q).f.paid=q.f.act.what.units := by rw [Facts.paid,if_pos paid];rfl
  have l := (within h).2.1
  rw [same] at u l
  rw [k]
  exact ⟨step.1,c,u,rfl,rfl,rfl,l,step.2.2⟩

def splitMoney (f : Recipient.File) (q : File) (i : Competition.Attach.Inventory) :=
  if gate f q.f.t then inventory (fixed q) i else []

theorem sameRight (f q i b) (h : b∈splitMoney f q i) :
    ∃ p,right f q=some p ∧
      b.security.old+b.money.old+b.shortfall.original=p.remaining ∧
      b.security.fresh+b.money.fresh+b.shortfall.successor=p.acquired.units ∧
      p.remaining+p.acquired.units≤q.f.bond.units := by
  unfold splitMoney at h
  split at h
  · next a =>
    obtain ⟨_,_,_,_,p,_,w,r⟩ := (deposited ..).mp h
    obtain ⟨x,y,_⟩ := Competition.stock ((Competition.both_iff ..).mpr r)
    exact ⟨p,by simpa [right,examine,a,inspect] using w,x,y,(Benefit.extent _ _ _ _ _ _ w).1⟩
  · simp at h
end Dogma.Agency.Other
