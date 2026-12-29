import Dogma.InjuryTitle
import Dogma.PolicyLiabilityResult
set_option autoImplicit false
namespace Dogma.One.Injury.Title
open Dogma.Cession.Policy


inductive Interest where
  | property (i : Key)
  | bodily (i : Key)
  | personal (i : Key) (inseparable : Bool)
  deriving Repr, DecidableEq

def Interest.subject : Interest → Injury
  | .property i => .property i
  | .bodily i | .personal i _ => .personal i

def Interest.legal : Interest → Cession.Kind
  | .property _ => .ordinary
  | .bodily _ => .bodily
  | .personal _ q => if q then .otherInseparable else .ordinary

structure Dossier where
  event : Item Event
  holder : Site
  interest : Interest
  assessment : Assessment
  contract : Bond
  risk : Key
  applicable : Evidence
  proof : Liability.File
  disbursements : List Tranche

def right (i : Dossier) (b : Bond) : Cession.Right :=
  ⟨b,i.interest.legal,i.assessment.terms⟩

def exposure (i : Dossier) (b : Bond) : Claim :=
  ⟨i.event.uid,i.event.time,b.creditor,b.debtor,i.contract.debtor,i.risk,
    i.contract,right i b,i.applicable⟩



inductive Decision where
  | incomplete
  | wrongSubject
  | retained (b : Bond)
  | examined (b : Bond) (status : Liability.Status) (cases : List Liability.Account)
  deriving Repr, DecidableEq

structure Result where
  obligation : Option Obligation
  payouts : List (Item Delivery)
  decision : Decision
  deriving Repr, DecidableEq

def answer (i : Dossier) (t : Moment) : Decision :=
  match value i.event i.holder t (some i.assessment) with
  | none => .incomplete
  | some b =>
    if i.event.what.interest ≠ i.interest.subject then .wrongSubject
    else if i.interest.legal ≠ .ordinary then .retained b
    else
      let f := exposure i b
      .examined b (Liability.check i.proof f i.disbursements t)
        (Liability.answers i.proof f i.disbursements t)

def review (i : Dossier) (t : Moment) : Result :=
  ⟨arise i.event i.holder t,i.disbursements.map Tranche.receipt,answer i t⟩

def Priced (i : Dossier) (t : Moment) (b : Bond) :=
  Delict i.event i.holder t ∧ Determined (content i.event) i.assessment t ∧
    b=liquid (content i.event) i.assessment ∧ i.event.what.interest=i.interest.subject

theorem matching (i t b) : Priced i t b ↔
    value i.event i.holder t (some i.assessment)=some b ∧
    i.event.what.interest=i.interest.subject := by
  simp [Priced,value_iff,and_assoc]

theorem retained_iff (i t b) :
    (review i t).decision=.retained b ↔ Priced i t b ∧ i.interest.legal≠.ordinary := by
  rw [matching]
  simp only [review,answer]
  cases value i.event i.holder t (some i.assessment) with
  | none => simp
  | some w =>
    by_cases u : i.event.what.interest=i.interest.subject <;>
      by_cases q : i.interest.legal=.ordinary <;> simp [u,q,eq_comm]

theorem bodily {i t b k} (h : Priced i t b) (j : i.interest=.bodily k) :
    (review i t).decision=.retained b ∧
    ∀ e date mode, Cession.change (right i b) e date mode=none := by
  have u : i.interest.legal ≠ .ordinary := by rw [j]; exact nofun
  exact ⟨(retained_iff ..).mpr ⟨h,u⟩,fun e date mode => Cession.fixed _ e date mode u⟩

theorem examined_iff (i t b st ys) :
    (review i t).decision=.examined b st ys ↔
    Priced i t b ∧ i.interest.legal=.ordinary ∧
      Liability.check i.proof (exposure i b) i.disbursements t=st ∧
      Liability.answers i.proof (exposure i b) i.disbursements t=ys := by
  rw [matching]
  simp only [review,answer]
  cases value i.event i.holder t (some i.assessment) with
  | none => simp
  | some w =>
    by_cases u : i.event.what.interest=i.interest.subject <;>
      by_cases q : i.interest.legal=.ordinary <;> simp [u,q]
    rintro rfl; rfl

theorem joint_iff (i t z b p) :
    ((review i t).obligation=some z ∧
      ∃ ys, (review i t).decision=.examined b .ready ys ∧ p ∈ ys) ↔
    z=content i.event ∧ Priced i t b ∧ i.interest.legal=.ordinary ∧
      Liability.Consistent i.proof (exposure i b) i.disbursements t p := by
  constructor
  · rintro ⟨o,ys,g,h⟩
    obtain ⟨pr,l,_,rfl⟩ := (examined_iff ..).mp g
    exact ⟨((arise_iff ..).mp o).2,pr,l,(Liability.answers_iff ..).mp h⟩
  · rintro ⟨rfl,v,l,w⟩
    exact ⟨(arise_iff ..).mpr ⟨v.1,rfl⟩,_,(examined_iff ..).mpr
      ⟨v,l,(Liability.check_iff ..).mpr w.1,rfl⟩,(Liability.answers_iff ..).mpr w⟩

end Dogma.One.Injury.Title
