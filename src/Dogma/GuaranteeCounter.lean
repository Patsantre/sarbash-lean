import Dogma.GuaranteeAutonomy
import Dogma.GuaranteeCertificate
import Dogma.CessionSource



set_option autoImplicit false
namespace Dogma.Guarantee.Autonomy.Counter
open Obligations.IndependentGuarantee (AssignedSetoff)
open Offset.Veto.Roles (Permission Version refused)
structure Assent where
  transfer : Cession.Move
  byWhom : Person
  date : Moment
def prior (m : Cession.Move) (a : Assent) :=
  a.transfer==m && a.byWhom==m.debtor && a.date.through m.date

structure File where
  edition : Intake.Dispatch
  terms : AssignedSetoff Key
  marks : List Certificate.Attestation
  own : Cession.Right
  move : Cession.Move
  pact : Cession.Bargain
  permitted : Bool
  consents : List Assent
  agreements : List Consent
  notice : Item Offset.Statement
  due : Moment
  currency : Key
  before : Nat

def paper (x : File) : Certificate.Paper :=
  ⟨{Intake.original x.edition with assignedSetoff:=x.terms},x.edition.since⟩

def entry (x : File) : Cession.Event := ⟨x.move,.agreement x.pact,some x.move.date⟩
def fitsFile (x : File) :=
  let g := x.edition.text
  three g.parties && x.move.old==g.parties.principal && x.move.next==g.parties.guarantor &&
    x.move.debtor==g.parties.named && x.move.id != x.notice.uid &&
    g.object==.money x.currency && g.issued.through x.due && g.issued.through x.notice.time &&
    Intake.left x.edition x.notice.time &&
    Certificate.inspect (paper x) g.parties.guarantor x.marks .yes
      (Intake.chronology x.edition silent x.notice.time) x.notice.time==
      some (Intake.Result.nominal x.before) && decide (0<x.before)

theorem fitsFile_iff (x) : fitsFile x=true ↔
    let g := x.edition.text
    three g.parties=true ∧ x.move.old=g.parties.principal ∧ x.move.next=g.parties.guarantor ∧
    x.move.debtor=g.parties.named ∧ x.move.id≠x.notice.uid ∧
    g.object=.money x.currency ∧ g.issued.through x.due=true ∧
    g.issued.through x.notice.time=true ∧ Intake.Left x.edition x.notice.time ∧
    Certificate.inspect (paper x) g.parties.guarantor x.marks .yes
      (Intake.chronology x.edition silent x.notice.time) x.notice.time=
      some (.nominal x.before) ∧ 0<x.before := by
  simp [fitsFile,Intake.left_iff,and_assoc]

def authority (x : File) (t : Moment) : Permission :=
  ⟨true,(paper x).text.assignedSetoff.permits x.move.key,
    x.agreements.any (clause x.edition.text x.move.key t),x.consents.any (prior x.move)⟩

theorem quote (x t) : refused .quoted (authority x t)=false ↔
    x.terms.permits x.move.key=true ∨
    ∃ c ∈ x.agreements, c.guarantee=x.edition.text.id ∧
      c.signer=x.edition.text.parties.guarantor ∧ c.beneficiary=x.edition.text.parties.named ∧
      c.claim=x.move.key ∧ c.effective.through t=true := by
  cases h : x.terms.permits x.move.key <;> simp [refused,authority,paper,clause,List.any_eq_true,and_assoc,h]

theorem reason (x t) : refused .explanation (authority x t)=false ↔
    ∃ a ∈ x.consents, a.transfer=x.move ∧ a.byWhom=x.move.debtor ∧
      a.date.through x.move.date=true := by
  simp [refused,authority,prior,List.any_eq_true,and_assoc]
inductive Read where | quoted | explanation | union
  deriving Repr, DecidableEq
def veto (v : Read) (p : Permission) :=
  match v with
  | .quoted => refused .quoted p
  | .explanation => refused .explanation p
  | .union => refused .quoted p && refused .explanation p

theorem combined (p) : veto .union p=false ↔
    refused .quoted p=false ∨ refused .explanation p=false := by
  cases a : refused .quoted p <;> cases b : refused .explanation p <;> simp [veto,a,b]

end Dogma.Guarantee.Autonomy.Counter
