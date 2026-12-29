import Dogma.DebtFormReview


set_option autoImplicit false
namespace Dogma.Assumption.Formal.Paperwork
open Obligations.ClaimTransfer.Formality
open Cession.Archive (clock)
open Cession.Form (When registry Registry)

structure Note where
  draft : Draft
  act : RegistryEntry Key Person

structure Index where
  source : Bond
  rule : Registry
  entries : List Note
  complete : Dogma.Evidence

def entries (x : Folder) (z : Index) :=
  (z.entries.filter (fun r => r.draft==x.draft)).map Note.act

theorem sameDraft (x z e) :
    e∈entries x z ↔ ∃ n∈z.entries,n.draft=x.draft ∧ n.act=e := by
  simp [entries,List.mem_map,List.mem_filter,and_assoc]


def sameKey (p q : Key) := @BEq.beq Key instBEqOfDecidableEq p q
theorem keys (p q) : sameKey p q=true ↔ p=q := by
  change decide (p=q)=true ↔ p=q
  simp

def record (x : Folder) (z : Index) (k : Key) :=
  (entries x z).filter fun e =>
    Cession.Form.identifies e.ref (fields x.draft x.accepted) && sameKey e.registry k &&
    e.kind==EntryKind.registered && !((clock x.cut).before e.time)

def Relevant (x : Folder) (z : Index) (k : Key) (e : RegistryEntry Key Person) :=
  (∃ n∈z.entries,n.draft=x.draft ∧ n.act=e) ∧ Related x.draft e.ref ∧
    e.registry=k ∧ e.kind=.registered ∧ (clock x.cut).before e.time=false

theorem related (x z k e) : e∈record x z k ↔ Relevant x z k e := by
  simp [record,Relevant,List.mem_filter,sameDraft,linked,keys,and_assoc]

def facts (x : Folder) (z : Index) (k : Option Key) :=
  {basic x with originalRegistry:=k,entries:=entries x z}

def working (x : Folder) (z : Index) (k : Option Key) (b : Knowledge) :=
  (facts x z k).registrationAt
    (fun r => Cession.Form.identifies r (fields x.draft x.accepted)) (clock x.cut) b

def present (x : Folder) (z : Index) (v : When) (b : Knowledge) :=
  if matchPage x && z.source==x.source && z.complete==.yes then
    (registry v z.rule).map fun k => (k,working x z k b)
  else none

def Ready (x : Folder) (z : Index) (v : When) (k : Option Key) :=
  Matched x ∧ z.source=x.source ∧ z.complete=.yes ∧ registry v z.rule=some k

theorem requires (x z v k b p) :
    present x z v b=some (k,p) ↔ Ready x z v k ∧ working x z k b=p := by
  simp only [present,Ready,←matched]
  split
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    cases e : registry v z.rule <;> simp [h,e]
    rintro rfl
    rfl
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    constructor
    · intro e;cases e
    rintro ⟨⟨g,j,o,_⟩,_⟩
    exact (h ⟨⟨g,j⟩,o⟩).elim

def NoPrior (x z k) :=
  ∀ e,Relevant x z k e → e.time.before (clock x.accepted)=false

def seen (x z k) := ∃ e,Relevant x z k e

def missing : Knowledge → Effect
  | .neitherKnewNorShouldKnow => .protectedThirdParty
  | .knewOrShouldKnow => .informedThirdParty
  | .unresolved => .knowledgeEvidence

theorem process (x z k b) :
    (working x z (some k) b=.ok .registered ↔ NoPrior x z k ∧ seen x z k) ∧
    (working x z (some k) b=.ok (missing b) ↔ NoPrior x z k ∧ ¬seen x z k) ∧
    (working x z (some k) b=.error .chronology ↔ ¬NoPrior x z k) := by
  have now : seen x z k ↔ (record x z k).isEmpty=false := by
    simp only [seen,←related]
    cases record x z k with
    | nil => simp [List.isEmpty]
    | cons e l => exact ⟨fun _ => rfl,fun _ => ⟨e,by simp⟩⟩
  have valid : NoPrior x z k ↔
      (record x z k).any (fun e => e.time.before (clock x.accepted))=false := by
    rw [Bool.eq_false_iff,Ne,List.any_eq_true]
    simp [NoPrior,related]
  rw [now,valid]
  have f : working x z (some k) b=
      (if (record x z k).any (fun e => e.time.before (clock x.accepted)) then
       .error .chronology else
       if !(record x z k).isEmpty then .ok .registered else .ok (missing b)) := by
    unfold working FileFacts.registrationAt
    simp only [show (facts x z (some k)).publicity=.ordinary from rfl,
      show (facts x z (some k)).originalRegistry=some k from rfl,
      show (facts x z (some k)).agreed=clock x.accepted from rfl,
      show (facts x z (some k)).entries=entries x z from rfl,bind,Except.bind,pure,Except.pure]
    cases b <;> rfl
  rw [f]
  cases (record x z k).any (fun e => e.time.before (clock x.accepted)) <;>
    cases (record x z k).isEmpty <;> cases b <;> simp [missing]
end Dogma.Assumption.Formal.Paperwork
