import Dogma.DebtRegistrationMembers




set_option autoImplicit false

namespace Dogma.Assumption.Takeover.Silence

open Dogma.Assumption.Formal.Paperwork
open Cession.Archive (clock)
open Cession.Form (Standard known rank)
open Obligations.ClaimTransfer.Formality (Level)


def Checked (x : Folder) : Prop :=
  let t := x.draft.text
  let p := x.evidence.page
  t.subject=x.source ∧ t.subject.key=t.ref.debt ∧ t.subject.deal=t.ref.contract ∧
  t.subject.creditor=t.ref.creditor ∧ t.subject.debtor=t.ref.original ∧
  0<t.subject.units ∧
  (t.ref.original≠t.ref.creditor ∧ t.ref.original≠t.ref.incoming ∧ t.ref.creditor≠t.ref.incoming) ∧
  x.evidence.draft=x.draft ∧ Related x.draft p.ref ∧
  (∀ i, i∈(deal x.draft).participants ↔ i∈x.evidence.assent) ∧
  p.executed=clock x.accepted ∧ x.accepted.through x.cut=true ∧ x.cut.through x.seen=true ∧
  x.seen.through x.through=true ∧ p.availableAsEvidence.before p.executed=false ∧
  (clock x.seen).before p.availableAsEvidence=false

def inspect (x : Folder) : Bool :=
  let t := x.draft.text
  let p := x.evidence.page
  t.subject==x.source && t.subject.key==t.ref.debt && t.subject.deal==t.ref.contract &&
  t.subject.creditor==t.ref.creditor && t.subject.debtor==t.ref.original &&
  decide (0<t.subject.units) && Assumption.parties (deal x.draft) &&
  x.evidence.draft==x.draft && Cession.Form.identifies p.ref (fields x.draft x.accepted) &&
  (deal x.draft).participants.all (fun i => decide (i∈x.evidence.assent)) &&
  x.evidence.assent.all (fun i => decide (i∈(deal x.draft).participants)) &&
  p.executed==clock x.accepted && x.accepted.through x.cut && x.cut.through x.seen &&
  x.seen.through x.through && !(p.availableAsEvidence.before p.executed) &&
  !((clock x.seen).before p.availableAsEvidence)

theorem inspected (x) : inspect x=true ↔ Checked x := by
  have both (a b : List Person) :
      (∀ p,p∈a ↔ p∈b) ↔ (∀ p∈a,p∈b) ∧ (∀ p∈b,p∈a) :=
    ⟨fun h => ⟨fun p => (h p).mp,fun p => (h p).mpr⟩,fun ⟨h,g⟩ p => ⟨h p,g p⟩⟩
  simp only [inspect,Checked,Bool.and_eq_true,beq_iff_eq,Assumption.parties,bne_iff_ne,
    linked,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true,both,and_assoc]
  simp [deal,Takeover.pact]


theorem oldGate (x : Folder) : matchPage x=true ↔ Checked x ∧
    (x.draft.text.subject.conduct=.doAct ∨ x.draft.text.clause=.release) := by
  rw [matched]
  simp only [Matched,Takeover.Subject,Checked]
  constructor
  · rintro ⟨s,⟨k,d,c,o,g,n⟩,h⟩
    exact ⟨⟨s,k,d,c,o,n,h⟩,g⟩
  rintro ⟨⟨s,k,d,c,o,n,h⟩,g⟩
  exact ⟨s,⟨k,d,c,o,g,n⟩,h⟩

def form (x : Folder) (v : Standard) :=
  if inspect x then Cession.Form.fits v x.origin (level x) else none

theorem adequateForm (x v) : form x v=some true ↔
    Checked x ∧ ∃ a,known x.origin=some a ∧ rank a ≤ rank (level x) ∧
      (v=.minimum ∨ a=level x) := by
  cases h : inspect x <;> simp [form,h,←inspected,Cession.Form.comply]

theorem oldForm (x : Folder)
    (h : x.draft.text.subject.conduct=.doAct ∨ x.draft.text.clause=.release) (v) :
    form x v=standard x v := by
  have k : matchPage x=inspect x := by
    rw [Bool.eq_iff_iff,oldGate,inspected,and_iff_left h]
  simp only [form,standard,k,level]




private def witness (x : Folder) : Folder :=
  let b := {x.source with conduct:=.doAct}
  let d := {x.draft with text:={x.draft.text with subject:=b}}
  {x with source:=b,draft:=d,evidence:={x.evidence with draft:=d}}

private theorem usable (x : Folder) (h : Checked x) : Matched (witness x) := by
  obtain ⟨s,k,d,c,o,n,p,_,l,a,m⟩ := h
  rw [←matched,oldGate]
  rw [s] at k d c o n
  exact ⟨⟨rfl,k,d,c,o,n,p,rfl,l,a,m⟩,Or.inl rfl⟩

theorem evaluated (x : Folder) (h : Checked x) (a : Level) (e : known x.origin=some a) :
    transaction x=.ok (rating a (level x)) := by
  rw [←basis x a e]
  exact applies (witness x) (usable x h)

theorem minimum (x : Folder) (h : Checked x) (a : Level) (e : known x.origin=some a) :
    form x .minimum=some true ↔ transaction x=.ok ⟨a,level x,.compliant,false⟩ := by
  rw [adequateForm,evaluated x h a e]
  simp [h,e,←Cession.Form.level_iff]
  cases a <;> cases level x <;> decide

theorem notary (x : Folder) (h : Checked x) (choice : Bool)
    (e : x.origin=.deal .notarial choice) (v : Standard) :
    form x v=some true ↔ x.evidence.page.medium=.notarized true true := by
  rw [adequateForm]
  simp [h,e,known,level]
  generalize x.evidence.page.medium = m
  cases m with
  | oral => cases v <;> decide
  | paper a => cases a <;> cases v <;> decide
  | notarized a b | electronic a b | exchangedDocuments a b | writtenOffer a b =>
    cases a <;> cases b <;> simp [Obligations.ClaimTransfer.Formality.Medium.level,rank]

theorem parties (x : Folder) (h : Checked x) (r : Assumption.Record) (g : Aligned x r) (i) :
    (i∈x.evidence.assent ↔ Wills.Voted (deal x.draft) r.assents x.accepted i) ∧
    (i∈x.evidence.assent ↔ Wills.Voted (deal x.draft) r.assents x.cut i) :=
  covers (witness x) r (usable x h) g i

end Dogma.Assumption.Takeover.Silence
