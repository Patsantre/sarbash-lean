import Dogma.OffsetAtReceipt
set_option autoImplicit false
namespace Dogma.Plural.Against.Timeline
open Passive ShareBack
open Fraction (Entry)

def untouched (f : Entry) :=
  f.steps.all (fun e => !Contract.insideTransfer f.b.file f.t e)

def redistribution (q : Inquiry) (own : Evidence) (u : Terms) :=
  (equivalent q own u).bind fun f =>
    if untouched f then calculate f.b f.payer f.t f.steps f.expense f.terms else none

theorem effects (q own u r) : redistribution q own u=some r ↔
    ∃ z k,run q=some z ∧ 0<z.extinguished ∧ q.a.said.what.received=some k ∧
    (∀ e∈comparison q k z.extinguished,Contract.insideTransfer q.a.loan.file k e=false) ∧
    (if !single q.a.loan (applied q).book q.a.via then some Result.outsideSingle else
      match own with
      | .yes => consequence q.a.loan.file q.a.via k u
      | .no => some .otherExpense
      | .conflict => some .conflictingExpense
      | .unknown => some .missing)=some r := by
  rw [redistribution,Option.bind_eq_some]
  constructor
  · rintro ⟨f,h,w⟩
    split at w <;> try contradiction
    rename_i x
    rw [(initial h).2] at w
    obtain ⟨z,k,m,p,t,rfl⟩ := (representation ..).mp h
    exact ⟨_,_,m,p,t,by simpa [untouched,List.all_eq_true] using x,by cases own <;> exact w⟩
  · rintro ⟨z,k,m,p,t,x,w⟩
    have h := (representation q own u _).mpr ⟨z,k,m,p,t,rfl⟩
    refine ⟨_,h,?_⟩
    have u' : untouched (Entry.mk q.a.loan q.a.via k (comparison q k z.extinguished) own u)=true := by
      simpa [untouched,List.all_eq_true] using x
    rw [if_pos u',(initial h).2]
    cases own <;> exact w

namespace Later
open Fraction.Insolvent (Line)
structure End where
  openFor : Person
  openAt : Moment
  bankruptcy : Evidence
  registry : Key
  closing : Windup.Entry
  noSpecial : Evidence
  noOtherTerms : Evidence
  fullLedger : Evidence

def matter (f : Entry) (d : End) : Fraction.Insolvent.Case :=
  ⟨f,d.openFor,d.openAt,d.bankruptcy,d.registry,d.closing,d.noSpecial,d.noOtherTerms,d.fullLedger⟩

def collect (q : Inquiry) (own : Evidence) (d : End) (s : Moment) (p : Person) :=
  (equivalent q own .ordinary).bind fun f => Fraction.Insolvent.net (matter f d) q.t s p

theorem afterLoss {q own d s p l} (h : collect q own d s p=some l) :
    ∃ z k,run q=some z ∧ 0<z.extinguished ∧ q.a.said.what.received=some k ∧
    own=.yes ∧ (applied q).book.due=0 ∧ byPerson q.a.via (applied q).book.credits=q.a.loan.file.face ∧
    p≠q.a.via ∧ p≠d.openFor ∧
    l.whole.total=l.gone.original*l.whole.count+l.gone.extinguished := by
  obtain ⟨f,e,m⟩ := Option.bind_eq_some.mp h
  obtain ⟨a,b,_,_,_,x,_⟩ := Fraction.Insolvent.once m
  have g := ((Fraction.Insolvent.settled ..).mp m).1
  obtain ⟨_,⟨t,w,_⟩,_⟩ := (Fraction.Insolvent.finish_iff ..).mp g
  have y : Fraction.Basis f := ((Fraction.Cash.money ..).mp w).1
  have atTime := (initial e).1
  have u := (Fraction.usable ..).mpr y
  simp only [Fraction.readyAt,Bool.and_eq_true,beq_iff_eq] at u
  have v := u.1.1.2
  unfold report at atTime
  split at atTime
  · have r := Option.some.inj atTime
    rw [r] at v
    simp only [single,Bool.and_eq_true,beq_iff_eq] at v
    obtain ⟨z,k,j,n,d0,rfl⟩ := (representation ..).mp e
    exact ⟨_,_,j,n,d0,u.1.2,v.1.2,v.2,a,b,x⟩
  contradiction
end Later
end Dogma.Plural.Against.Timeline
