import Dogma.DebtForm



set_option autoImplicit false
namespace Dogma.Assumption.Formal.Paperwork
open Obligations.ClaimTransfer.Formality
open Cession.Archive (clock chronology)

def basic (x : Folder) : FileFacts Key Person :=
  {source:=x.source.deal,originalForm:=Cession.Form.known x.origin,
   agreed:=clock x.accepted,completeThrough:=clock x.through,
   instruments:=[x.evidence.page],formSettledOn:=some (clock x.seen)}

def required (x : Folder) := (basic x).required

def transaction (x : Folder) :=
  (basic x).reviewTransaction x.draft.text.ref.contract
    (fun r => Cession.Form.identifies r (fields x.draft x.accepted))
    (fun p q => p != q && (deal x.draft).participants.contains p &&
       (deal x.draft).participants.contains q) (clock x.seen)

def level (x : Folder) := x.evidence.page.medium.level
def rating (r l : Level) : Review :=
  if l.satisfies r then ⟨r,l,.compliant,false⟩
  else if r=.notarial then ⟨r,l,.invalid,false⟩ else ⟨r,l,.evidenceMissing,true⟩

theorem applies (x : Folder) (h : Matched x) :
    transaction x=.ok (rating (required x) (level x)) := by
  obtain ⟨s,b,_,_,related,_,j,d,c,v,y,z⟩ := h
  have eq : x.draft.text.ref.contract=x.source.deal :=
    b.2.1.symm.trans (congrArg Bond.deal s)
  have f : (clock x.seen).before (clock x.accepted)=false := by
    rw [chronology]
    simp only [Moment.through_iff] at d c
    rw [Bool.eq_false_iff,Ne,Moment.before_iff]
    omega
  have i : (clock x.through).before (clock x.seen)=false := by
    rw [chronology]
    simp only [Moment.through_iff] at v
    rw [Bool.eq_false_iff,Ne,Moment.before_iff]
    omega
  have same := (linked _ x.accepted _).mpr related
  have back : (clock x.seen).before (clock x.seen)=false := by simp [chronology,Bool.eq_false_iff,Moment.before_iff]
  have q : x.evidence.page.availableAsEvidence.before (clock x.accepted)=false := j ▸ y
  unfold transaction FileFacts.reviewTransaction
  simp only [show (basic x).source=x.draft.text.ref.contract from eq.symm,
    show (basic x).completeThrough=clock x.through from rfl,
    show (basic x).agreed=clock x.accepted from rfl,
    show (basic x).instruments=[x.evidence.page] from rfl,
    show (basic x).formSettledOn=some (clock x.seen) from rfl,
    show (basic x).validation=none from rfl,
    show (basic x).agreedForConclusion=Level.oral from rfl,
    show (basic x).writingRule=WritingRule.proofRestriction from rfl,
    show (basic x).otherProof=Evidence.uncertain from rfl,
    show (basic x).provedOn=none from rfl,
    i,f,back,j,q,z,same,bne_self_eq_false,Option.any,forIn,List.forIn,List.forIn.loop,pure,Except.pure,bind,Except.bind]
  unfold rating level required
  cases (basic x).required <;> cases x.evidence.page.medium.level <;> rfl

theorem basis (x : Folder) (a) (g : Cession.Form.known x.origin=some a) :
    required x=a := by cases a <;> simp [required,basic,FileFacts.required,g,Level.join]

theorem shared (x : Folder) (a) (h : Matched x) (e : Cession.Form.known x.origin=some a) :
    standard x .minimum=some true ↔ transaction x=.ok ⟨a,level x,.compliant,false⟩ := by
  rw [adequate,applies x h,basis x a e]
  simp [h,e,←Cession.Form.level_iff]
  change (level x).satisfies a=true ↔ rating a (level x)=_
  cases a <;> cases level x <;> decide
end Dogma.Assumption.Formal.Paperwork
