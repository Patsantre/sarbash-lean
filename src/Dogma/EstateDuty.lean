import Dogma.EstateScope
import Dogma.PromisedAccess
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Inheritance
open Collateral Promise



structure FileData where
  words : Descriptor
  catalogue : List Bond
  deals : List Deal
  signed : Moment
  born : Moment
  defaultAt : Option Moment
  currency : Key

def applies (b : Case) (a : FileData) :=
  included b.payment.i a.words a.catalogue a.deals a.signed
    ⟨b.payment.primary.b,a.born,a.defaultAt⟩

def before (b : Case) (a : FileData) (t : Moment) : Frame :=
  let f := b.payment
  let d := f.primary.b
  let started := now (applies b a) a.signed t ⟨d,a.born,a.defaultAt⟩
  ⟨f.i,d,
    started && a.defaultAt.any (fun u => f.primary.terms.due.through u) && contract f.i.formation && f.active && f.i.activeOn t.day &&
    decide (f.i.effectiveFrom≤t.day ∧ f.i.route=.solidary ∧ d.conduct=.doAct ∧
      d.object=.money a.currency ∧ d.units=Volume.value b.claim Volume.all),
    some (covered b),a.currency,f.alreadySpent⟩

def own (b a t) := demand .ordinary (before b a t)

def Conditions (b : Case) (a : FileData) (t : Moment) :=
  let f := b.payment
  let d := f.primary.b
  Founded f.i ∧ applies b a=true ∧ a.signed.through t=true ∧
  (∃ u, a.defaultAt=some u ∧ a.born.through u=true ∧ u.through t=true) ∧
  a.defaultAt.any (fun u => f.primary.terms.due.through u)=true ∧
  contract f.i.formation=true ∧ f.active=true ∧ f.i.activeOn t.day=true ∧
  f.i.effectiveFrom≤t.day ∧ f.i.route=.solidary ∧ d.conduct=.doAct ∧
  d.object=.money a.currency ∧ d.units=Volume.value b.claim Volume.all ∧
  d.debtor=f.i.debtor ∧ d.creditor=f.i.creditor ∧
  (f.i.scope=.specified d.key ∨ f.i.scope=.allExistingAndFuture)

theorem before_iff (b a t) : eligible (before b a t)=true ↔ Conditions b a t := by
  simp only [threshold,before,Bool.and_eq_true,decide_eq_true_eq,available,Conditions,and_assoc]

theorem capacity (b a t) (h : Conditions b a t) :
    amount (before b a t) (covered b)=cap b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩ := h
  have l := Volume.boundary b.claim b.payment.i.covers
  rw [←e] at l
  cases k : b.payment.i.totalPaymentLimit with
  | some n => simp [before,amount,cap,remaining,k]
  | none => simp [before,amount,cap,remaining,k,covered,Nat.min_eq_left l]

theorem own_iff (b a t r) : own b a t=some r ↔
    Conditions b a t ∧ 0<cap b ∧
    r=⟨b.payment.i.creditor,b.payment.i.surety,b.payment.i.id,
       b.payment.primary.b.key,.money a.currency,cap b⟩ := by
  rw [own,action,before_iff]
  refine and_congr_right fun e => ?_
  simp only [show (before b a t).unpaid=some (covered b) from rfl,Option.some.injEq]
  constructor
  · rintro ⟨n,rfl,h⟩
    rw [capacity b a t e] at h
    exact h
  · intro h
    refine ⟨covered b,rfl,?_⟩
    rw [capacity b a t e]
    exact h

theorem timely (b a t r) (ok : own b a t=some r) :
    ∃ u, a.defaultAt=some u ∧ a.born.through u=true ∧
      b.payment.primary.terms.due.through u=true ∧ u.through t=true := by
  obtain ⟨⟨_,_,_,⟨u,h,p,k⟩,q,_⟩,_⟩ := (own_iff ..).mp ok
  rw [h] at q
  exact ⟨u,h,p,q,k⟩

theorem oneCase (b a r w answer)
    (due : own b a b.payment.move.date=some r)
    (ok : assess b w=some answer) :
    ∃ z, titleOf b=some z ∧ r.p=z.successor.creditor ∧
      r.principal=z.successor.key ∧ z.successor.units≤r.qty ∧
      r.qty=cap b ∧
      answer=(w.estate.heir,r.p,w.estate.death.through b.payment.move.date,
        b.payment.move.date.through w.estate.death,r.qty,z.held,z.successor.units,
        Rank.possible w.estate z.successor.units-w.fromHeir,z.successor.units-w.fromHeir) := by
  obtain ⟨_,_,rfl⟩ := (own_iff ..).mp due
  obtain ⟨_,z,yes,rfl⟩ := (inspect_iff ..).mp ok
  have fact := (title ..).mpr ((Papers.convey_iff ..).mp yes).2.2
  obtain ⟨k,_,_,p,_,h,_⟩ := extent _ _ _ fact
  refine ⟨z,yes,p.symm,k.symm,(bounds _ _ yes).2.2.1,rfl,?_⟩
  simp only [p,h]

end Dogma.Personal.Transfer.Inheritance
