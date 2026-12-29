import Dogma.SuretyAlert
set_option autoImplicit false
namespace Dogma.Personal.Alert
open Secondary.Warning (duties)
open Secondary.Warning.Trials (stage caseFile proof notified)
def first : Defect := ⟨1,⟨12,1⟩⟩
def second : Defect := ⟨2,⟨13,2⟩⟩
def receipt : Paper := ⟨21,1,⟨15,1⟩,true,false⟩
def report (n : Nat) : Sent := ⟨2,3,22,n,⟨16,n⟩⟩
def basic : File :=
  ⟨caseFile,⟨18,1⟩,notified,[],[first,second],[receipt,⟨22,2,⟨16,1⟩,true,false⟩],
    [report 1],[report 21],false⟩
def given : File := {basic with told:=[report 1,report 2],sent:=[report 21,report 22]}
def chapter (x : File) (r : Consequence) := lost .objection .claim r x first true

theorem timing :
    stages (some ⟨1,0⟩) (some ⟨5,1⟩) ⟨4,1⟩=(true,false) ∧
    stages (some ⟨1,0⟩) (some ⟨5,1⟩) ⟨5,1⟩=(true,true) ∧
    stages none (some ⟨5,1⟩) ⟨5,1⟩=(false,true) ∧
    notice .claim stage basic.stop notified []=true ∧
    notice .lawsuit stage basic.stop notified []=false ∧
    notice .claim caseFile basic.stop [] [Secondary.Warning.Trials.summoned]=true ∧
    notice .claim caseFile basic.stop [] [{Secondary.Warning.Trials.summoned with what:=⟨3,4,23⟩}]=false ∧
    notice .claim caseFile basic.stop [proof 18 2 0] []=true ∧
    notice .claim caseFile basic.stop [proof 18 2 2] []=false ∧
    duties caseFile basic.stop [] [Secondary.Warning.Trials.summoned]=false ∧
    duties caseFile basic.stop notified [Secondary.Warning.Trials.summoned]=true := by decide

theorem omission :
    chapter basic .all=true ∧ chapter basic .each=false ∧
    lost .objection .claim .each basic second true=true ∧
    lost .objection .claim .each basic second false=false ∧
    chapter given .all=false ∧ chapter {given with sent:=[report 21]} .all=true ∧
    chapter {given with sent:=[report 21,{report 22 with target:=1}]} .all=true ∧
    chapter {given with sent:=[report 21,{report 22 with received:=⟨18,1⟩}]} .all=true ∧
    chapter {basic with agreement:=true} .all=false ∧ chapter {basic with letters:=[]} .all=false := by decide
theorem proofSubject :
    needed .request basic first receipt=false ∧
    needed .objection basic first receipt=true ∧
    needed .request basic first {receipt with forDefence:=false,forClaim:=true}=true ∧
    needed .objection basic first {receipt with forDefence:=false,forClaim:=true}=false ∧
    needed .request basic first {receipt with forClaim:=true}=true ∧
    needed .objection basic first {receipt with forClaim:=true}=true ∧
    disclosed .request {basic with sent:=[]} first=true ∧
    disclosed .objection {basic with sent:=[]} first=false ∧
    disclosed .objection {basic with sent:=[],proof:=[]} first=true := by decide

open Obligations.Surety (ObjectionNotice ObjectionStatus)
def mainStatus (n : ObjectionNotice) :=
  if n.bindingRulingOnIssue then ObjectionStatus.priorRulingControls
  else if n.retainedByAgreement || !n.debtorInformed n.lastOpportunity ||
    n.lastOpportunity < n.objectionKnownFrom then .preserved
  else if (n.outstanding n.lastOpportunity).reportObjection ||
    (n.outstanding n.lastOpportunity).provideEvidence then .cannotRaiseAgainstSurety else .preserved

theorem precise (n : ObjectionNotice) :
    mainStatus n ≠ n.status ↔ n.bindingRulingOnIssue=false ∧ n.retainedByAgreement=false ∧
      n.debtorInformed n.lastOpportunity=true ∧ n.objectionKnownFrom≤n.lastOpportunity ∧
      (n.outstanding n.lastOpportunity).reportObjection=false ∧
      (n.outstanding n.lastOpportunity).provideEvidence=true ∧ n.response=.omitted := by
  simp only [mainStatus,ObjectionNotice.status]
  split
  · simp_all
  split
  · simp_all;intro h i j;simp_all;omega
  split <;> split <;> simp_all <;> omega

def profile (r e : Nat) (omitted agree : Bool) : ObjectionNotice where
  demandOn:=1
  lastOpportunity:=5
  ordered:=by decide
  noticeToDebtor:=.received 2
  objectionKnownFrom:=2
  reportedToSurety:=.received r
  evidenceAvailableOn:=some 4
  evidenceSent:=.received e
  response:=if omitted then .omitted else .raised
  retainedByAgreement:=agree
def net (s : ObjectionStatus) := if s=.preserved then 1500 else 2100
def sheet (r e : Nat) (omitted agree : Bool) :=
  let n := profile r e omitted agree
  [net (mainStatus n),net n.status,if mainStatus n=n.status then 0 else 1,
    if (n.outstanding 5).provideEvidence then 1 else 0]
theorem archived :
    sheet 3 6 true false=[2100,1500,1,1] ∧ sheet 3 5 true false=[1500,1500,0,0] ∧
    sheet 3 6 false false=[2100,2100,0,1] ∧ sheet 3 6 true true=[1500,1500,0,1] := by decide
end Dogma.Personal.Alert
