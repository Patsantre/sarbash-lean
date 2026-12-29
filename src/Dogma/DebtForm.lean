import Dogma.Takeover



set_option autoImplicit false
namespace Dogma.Assumption.Formal.Paperwork
open Obligations.DebtAssumption
open Obligations.ClaimTransfer.Formality
open Cession.Archive (clock)
open Cession.Form (Origin Standard)
structure Draft where
  text : Takeover.Text
  parties : Signers
  deriving DecidableEq
def deal (a : Draft) : Pact := {Takeover.pact a.text with signers:=a.parties}
def first (a : Draft) :=
  if a.parties=.creditorAndIncoming then a.text.ref.creditor else a.text.ref.original


def fields (a : Draft) (d : Moment) : Cession.Move :=
  let r := a.text.ref
  ⟨r.agreement,r.contract,r.debt,r.original,first a,r.incoming,d⟩

def Related (a : Draft) (r : Reference Key Person) :=
  r.contract=a.text.ref.contract ∧ r.deal=a.text.ref.agreement ∧
  r.assignor=first a ∧ r.assignee=a.text.ref.incoming ∧
  ∀ ks,r.rights=some ks → a.text.ref.debt ∈ ks

theorem linked (a d r) :
    Cession.Form.identifies r (fields a d)=true ↔ Related a r :=
  Cession.Form.linked r (fields a d)

structure Document where
  draft : Draft
  assent : List Person
  page : Instrument Key Person

structure Folder where
  source : Bond
  draft : Draft
  accepted : Moment
  through : Moment
  cut : Moment
  seen : Moment
  origin : Origin
  evidence : Document

def matchPage (x : Folder) :=
  let a := x.draft
  let p := x.evidence
  let i := p.page
  a.text.subject==x.source && Takeover.fits a.text && Assumption.parties (deal a) &&
  p.draft==a && Cession.Form.identifies i.ref (fields a x.accepted) &&
  (deal a).participants.all (fun k => decide (k∈p.assent)) &&
  p.assent.all (fun k => decide (k∈(deal a).participants)) &&
  i.executed==clock x.accepted && x.accepted.through x.cut &&
  x.cut.through x.seen && x.seen.through x.through &&
  !(i.availableAsEvidence.before i.executed) && !((clock x.seen).before i.availableAsEvidence)

def Matched (x : Folder) :=
  let a := x.draft
  let p := x.evidence
  let i := p.page
  a.text.subject=x.source ∧ Takeover.Subject a.text ∧
  (a.text.ref.original≠a.text.ref.creditor ∧ a.text.ref.original≠a.text.ref.incoming ∧
   a.text.ref.creditor≠a.text.ref.incoming) ∧
  p.draft=a ∧ Related a i.ref ∧
  (∀ k,k∈(deal a).participants ↔ k∈p.assent) ∧
  i.executed=clock x.accepted ∧ x.accepted.through x.cut=true ∧
  x.cut.through x.seen=true ∧ x.seen.through x.through=true ∧
  i.availableAsEvidence.before i.executed=false ∧ (clock x.seen).before i.availableAsEvidence=false

theorem matched (x) : matchPage x=true ↔ Matched x := by
  simp only [matchPage,Matched,Bool.and_eq_true,beq_iff_eq,Takeover.subject,
    Assumption.parties,bne_iff_ne,linked,List.all_eq_true,decide_eq_true_eq,
    Bool.not_eq_true,and_assoc]
  have q (xs ys : List Person) :
      (∀ k,k∈xs ↔ k∈ys) ↔ (∀ k∈xs,k∈ys) ∧ (∀ k∈ys,k∈xs) :=
    ⟨fun m => ⟨fun k => (m k).mp,fun k => (m k).mpr⟩,
     fun ⟨p,g⟩ k => ⟨p k,g k⟩⟩
  rw [q]
  simp [deal,Takeover.pact,and_assoc]

def standard (x : Folder) (v : Standard) :=
  if matchPage x then Cession.Form.fits v x.origin x.evidence.page.medium.level else none

theorem adequate (x v) : standard x v=some true ↔
    Matched x ∧ ∃ a,Cession.Form.known x.origin=some a ∧
      Cession.Form.rank a ≤ Cession.Form.rank x.evidence.page.medium.level ∧
      (v=.minimum ∨ a=x.evidence.page.medium.level) := by
  cases h : matchPage x <;> simp [standard,h,←matched,Cession.Form.comply]

theorem signed (x : Folder) (h : Matched x) :
    x.draft.text.ref.incoming∈x.evidence.assent ∧
    (x.draft.text.ref.creditor∈x.evidence.assent ↔ x.draft.parties≠.debtors) ∧
    (x.draft.text.ref.original∈x.evidence.assent ↔ x.draft.parties≠.creditorAndIncoming) := by
  obtain ⟨_,_,⟨a,b,c⟩,_,_,p,_⟩ := h
  simp only [←p]
  cases e : x.draft.parties <;>
    simp [deal,Takeover.pact,Agreement.participants,e,a,b,c,Ne.symm a]
end Dogma.Assumption.Formal.Paperwork
