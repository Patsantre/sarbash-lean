import Dogma.MercyLedger



set_option autoImplicit false
namespace Dogma.Mercy.Notice.Silence
open Forgiveness

structure Offer where
  bond : Bond
  letter : Item Letter
  limit : Nat
  purpose : Will
  form : Bool
  deriving DecidableEq, Repr
structure Docket where
  facts : Case
  original : Offer
  received : Moment
  seen : Moment
  rights : List Interest
  complete : Evidence
  deriving DecidableEq, Repr

def agreement (d : Docket) : Pact :=
  let x := d.facts.notice.message
  ⟨x.uid,x.deal,x.what.debt,x.what.fromWhom,x.what.forWhom,true,
   !objects d.facts.original d.facts.notice d.seen,d.received,d.facts.amount,
   d.original.purpose,d.original.form⟩

def valid (d : Docket) :=
  let a := d.facts
  let l := a.notice
  d.complete==Evidence.yes && d.original.bond==a.original &&
    d.original.letter==l.message && d.original.limit==a.amount &&
    d.original.form && admissible d.original.purpose && decide (0<a.amount) &&
    l.delivery==some d.received && d.received.through d.seen && l.limit.through d.seen &&
    proper a.original l d.seen &&
    l.message.what.harmsRights==d.rights.any (injury a.original l.message.uid) &&
    Trace.ordered a.paid && a.paid.all (nonoverlap a) &&
    a.paid.all (fun e => e.time != l.message.time && e.time.through d.seen) &&
    Trace.ordered l.mailed && l.mailed.all (fun e =>
      e.uid != l.message.uid && e.time != l.message.time && e.time != d.received &&
        e.time.through d.seen)

theorem silent (d) :
    (agreement d).debtorYes=true ↔ ¬Timely d.facts.original d.facts.notice d.seen := by
  simp [agreement,← objects_iff]

theorem effect (d) (h : valid d=true) :
    readAt .throughEnd d.facts.original d.facts.notice d.seen=some (.discharged d.received) ↔
      Agreement .contract (agreement d) d.facts.original d.seen d.rights := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  obtain ⟨_,_,_,_,f,g,u,k,r,t,p,b,_⟩ := h
  have l : address d.facts.original d.facts.notice=true := by
    simp only [proper,Bool.and_eq_true] at p
    exact p.1.1
  simp only [address,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at l
  obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := l
  rw [discharge,← Mercy.agreement]
  simp [Successful,passed,p,k,r,t,b,←objects_iff,agrees,agreement,l₁,l₂,l₃,l₄,l₅,
    f,g,u,and_comm]

def run (d : Docket) :=
  if valid d then issue .throughEnd .final d.facts d.seen d.seen else none

theorem contract (d z) :
    run d=some (.discharged d.received,z) ↔ valid d=true ∧
      Agreement .contract (agreement d) d.facts.original d.seen d.rights ∧
      Accounting d.facts.original.units (volume d.facts.original d.received d.facts.paid)
        (volume d.facts.original d.seen d.facts.paid) d.facts.amount z := by
  cases m : valid d
  · simp [run,m]
  have a := m
  simp only [valid,Bool.and_eq_true,and_assoc,Trace.ordered_iff,List.all_eq_true] at a
  obtain ⟨_,_,_,_,_,_,_,_,r,_,_,_,p,q,_⟩ := a
  rw [run,if_pos m,calculated,← effect _ m,← figureAt _ _ _ r]
  simp [since,p,Moment.through_iff]
  exact fun _ _ => q
end Dogma.Mercy.Notice.Silence
