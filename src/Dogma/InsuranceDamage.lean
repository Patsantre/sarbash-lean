import Dogma.InsuranceProof
set_option autoImplicit false
namespace Dogma.Cession.Policy.Insurance.Damage
open Dogma.One.Injury.Title


def documents (i : Dossier) (s : Certificate) : Insurance.File :=
  ⟨i.proof,i.interest,s⟩

inductive Result where
  | pending
  | inconsistent
  | retained (b : Bond)
  | allocation (b : Bond) (r : Review)
  deriving Repr, DecidableEq

def decideOn (i : Dossier) (s : Certificate) (t : Moment) : Result :=
  match value i.event i.holder t (some i.assessment) with
  | none => .pending
  | some b =>
    if i.event.what.interest ≠ i.interest.subject then .inconsistent
    else if i.interest.legal ≠ .ordinary then .retained b
    else .allocation b (Insurance.review (documents i s) (exposure i b) i.disbursements t)

structure Report where
  original : Option Obligation
  payments : List (Item Delivery)
  answer : Result
  deriving Repr, DecidableEq

def report (i : Dossier) (s : Certificate) (t : Moment) : Report :=
  ⟨arise i.event i.holder t,(seen i.disbursements t).map Tranche.receipt,decideOn i s t⟩

theorem original (i s w t) :
    (report i s t).original=(report i w t).original ∧
    (report i s t).payments=(report i w t).payments := ⟨rfl,rfl⟩

theorem personal (i s t b) :
    (report i s t).answer=.retained b ↔ Priced i t b ∧ i.interest.legal≠.ordinary := by
  rw [matching]
  simp only [report,decideOn]
  cases value i.event i.holder t (some i.assessment) with
  | none => simp
  | some w =>
    by_cases u : i.event.what.interest=i.interest.subject <;>
      by_cases q : i.interest.legal=.ordinary <;> simp [u,q,eq_comm]

theorem joined (i s t b r) :
    (report i s t).answer=.allocation b r ↔
    Priced i t b ∧ i.interest.legal=.ordinary ∧
      Insurance.review (documents i s) (exposure i b) i.disbursements t=r := by
  rw [matching]
  simp only [report,decideOn]
  cases value i.event i.holder t (some i.assessment) with
  | none => simp
  | some w =>
    by_cases u : i.event.what.interest=i.interest.subject <;>
      by_cases q : i.interest.legal=.ordinary <;> simp [u,q]
    rintro rfl; rfl

theorem oneFile (i s t z b p) :
    ((report i s t).original=some z ∧
      ∃ r, (report i s t).answer=.allocation b r ∧ p∈r.accounts) ↔
    z=content i.event ∧ Priced i t b ∧ i.interest.legal=.ordinary ∧
      Compatible (documents i s) (exposure i b) (seen i.disbursements t) t p := by
  constructor
  · rintro ⟨u,r,a,k⟩
    obtain ⟨v,h,rfl⟩ := (joined ..).mp a
    exact ⟨((arise_iff ..).mp u).2,v,h,(review_iff ..).mp k⟩
  · rintro ⟨rfl,v,h,q⟩
    exact ⟨(arise_iff ..).mpr ⟨v.1,rfl⟩,_,(joined ..).mpr ⟨v,h,rfl⟩,
      (review_iff ..).mpr q⟩

theorem sameMatter {i s t b r p} (h : (report i s t).answer=.allocation b r)
    (m : p∈r.accounts) :
    r.receipts=(report i s t).payments ∧ r.duty=i.contract ∧
    s.subject=i.interest ∧ s.loss=i.event.uid ∧ s.duty=i.contract ∧ s.insurance=.yes := by
  obtain ⟨_,_,rfl⟩ := (joined ..).mp h
  obtain ⟨⟨⟨_,⟨_,_,_,_,a,c,l,_⟩,_⟩,q,_⟩,_⟩ := (review_iff ..).mp m
  exact ⟨rfl,rfl,c,a,l,q⟩

end Dogma.Cession.Policy.Insurance.Damage
