import Dogma.GuaranteeClosing
import Dogma.AssumedThirdPledge





set_option autoImplicit false
namespace Dogma.Assumption.Protection.Independent
open Obligations.DebtAssumption
open Defence (Time)
open Cession.Archive (clock)
open Guarantee.End.Accord (atIssue text paid)
open Guarantee.End.Accord

structure Case where
  record : Defence.File
  letter : Closing.File
  permission : List Backup.Grant
  complete : Evidence
  seen : Moment

def note (x : Case) := text x.letter.source
def cut (x : Case) := x.letter.source.cut
def ref (x : Case) := x.record.agreement.ref
def grant (x : Case) : Backup.Security :=
  {ref:=ref x,id:=(note x).id,provider:=(note x).parties.guarantor,asset:=none,
   validFrom:=clock (atIssue x.letter.source),permissions:=x.permission,
   instrument:={securedId:=(note x).secured,method:=.independentGuarantee,effective:=true,principalLimit:=some x.letter.source.limit}}
def dossier (x : Case) : Backup.File := ⟨x.record,grant x,cut x,x.seen⟩

def relevant (x : Case) (t : Time) :=
  let p := (note x).parties
  let r := ref x
  (note x).secured==r.debt && p.principal==r.original && p.named==r.creditor &&
    Guarantee.three p && p.guarantor != r.incoming && (grant x).validFrom.before t &&
    !(clock (cut x)).before t && (cut x).through x.seen && x.complete==.yes

def Same (x : Case) (t : Time) :=
  let p := (note x).parties
  let r := ref x
  (note x).secured=r.debt ∧ p.principal=r.original ∧ p.named=r.creditor ∧
    p.principal≠p.named ∧ p.principal≠p.guarantor ∧ p.guarantor≠p.named ∧
    p.guarantor≠r.incoming ∧ (clock (atIssue x.letter.source)).before t=true ∧
    (clock (cut x)).before t=false ∧ (cut x).through x.seen=true ∧ x.complete=.yes

theorem connects (x t) : relevant x t=true ↔ Same x t := by
  simp only [relevant,Same,Guarantee.three,grant,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq,bne_iff_ne,and_assoc]




def pivot (t : Time) : Backup.Point := ⟨t,false,false,0,0⟩
def affirm (x t) := Backup.ascertain .permission (dossier x) (pivot t)
def Proved (x t) := ∃ p, Backup.PermissionFor .permission (dossier x) (pivot t) p ∧
   (clock x.seen).before p.known=false
def Absent (x t) := ¬∃ p, Backup.PermissionFor .permission (dossier x) (pivot t) p

theorem consent (x t) :
    (affirm x t=some true ↔ Proved x t) ∧ (affirm x t=some false ↔ Absent x t) :=
  Backup.evidence ..

def changes (x : Case) : Option (Time × Bool) := do
  let .ok (_,d) := Backup.current (dossier x) | none
  let some t := d.effective | none
  guard (d.finding==.transferred && d.mode.owesIncoming && !d.releaseDeclined &&
    relevant x t && Backup.dated .permission (dossier x) (pivot t))
  return (t,!d.mode.owesOriginal)

def Changed (x : Case) (t : Time) (released : Bool) :=
  ∃ s d, Backup.current (dossier x)=.ok (s,d) ∧ d.effective=some t ∧
    d.finding=.transferred ∧ d.mode.owesIncoming=true ∧ d.releaseDeclined=false ∧
    Same x t ∧ Backup.dated .permission (dossier x) (pivot t)=true ∧ (!d.mode.owesOriginal)=released

theorem decision (x t b) : changes x=some (t,b) ↔ Changed x t b := by
  cases u : Backup.current (dossier x) with
  | error e => simp [changes,u,Changed]
  | ok p =>
    rcases p with ⟨s,d⟩
    cases h : d.effective <;> simp [changes,u,Changed,h,guard,connects,and_assoc]
    rename_i z
    by_cases e : z=t <;> simp [e]

def endings (r : Guarantee.End.Reading) (x : Case) : Endings :=
  let s := x.letter.source
  let b := Closing.voluntary r x.letter s.cut
  ⟨paid (Closing.used r x.letter)==s.limit,decide ((note x).last<s.cut.day),
    b && x.letter.letter.isSome,b && x.letter.letter.isNone⟩

theorem alive (r x) :
    NoEnd (endings r x) ↔ ¬Closing.Ended r x.letter (cut x) := by
  rw [←Closing.reasons_iff]
  cases k : x.letter.letter <;>
    simp [NoEnd,endings,note,Closing.reasons,cut,Closing.used,k,Option.isNone,and_assoc]

end Dogma.Assumption.Protection.Independent
