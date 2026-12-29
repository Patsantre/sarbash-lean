import Dogma.InsurerAgentLaw



set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Policy.Insurance.Batch.Payee.Agent.Confirmations
open Liability
open Dogma.One.Injury.Title

def ok (i : Dossier) (f : Recipient.File) (ns : List Finding) (t : Moment) (x : Tranche) :=
  let ms := visible ns t x
  !ms.isEmpty && ms.all (fun n => Agent.line i f [n] t x)

def Concordant (i : Dossier) (f : Recipient.File) (ns : List Finding) (t : Moment) (x : Tranche) :=
  (∃ n, n ∈ visible ns t x) ∧ ∀ n∈visible ns t x, Leg i f [n] t x

theorem ok_iff (i f ns t x) : ok i f ns t x=true ↔ Concordant i f ns t x := by
  have ne (ms : List Finding) : (!ms.isEmpty)=true ↔ ∃ n, n ∈ ms := by
    cases ms with
    | nil => simp [List.isEmpty]
    | cons a as => exact iff_of_true rfl ⟨a,.head _⟩
  simp only [ok,Concordant,Bool.and_eq_true,ne,List.all_eq_true,line_iff]

theorem oldLine {i f ns t x} (a : Leg i f ns t x) : Concordant i f ns t x := by
  have one : ∃ n, visible ns t x=[n] := by
    have w := (line_iff ..).mpr a
    unfold line byAgent finding elsewhere exclusion at w
    cases e : visible ns t x with
    | nil => simp [e] at w
    | cons u us => cases us with
      | nil => exact ⟨u,rfl⟩
      | cons v vs => simp [e] at w
  obtain ⟨n,h⟩ := one
  have m : n ∈ visible ns t x := by rw [h]; exact .head _
  have q := (visible_iff ..).mp m
  have single : visible [n] t x=[n] := by simp [visible,q.2.1,q.2.2]
  refine ⟨⟨n,m⟩,?_⟩
  intro a' u
  simp [h] at u
  subst a'
  unfold Leg ThroughAgent Positive Outside Excluded at a ⊢
  simp only [single,h] at a ⊢
  exact a

inductive Status where
  | missing | wrongWire | unknown | conflict | inconsistent | confirmed | excluded
  deriving DecidableEq, Repr

def explain (i : Dossier) (f : Recipient.File) (ns : List Finding) (t : Moment) (x : Tranche) : Status :=
  let ms := visible ns t x
  if ms.isEmpty then .missing
  else if ms.any (fun n => n.loss != x.event || n.wire != x.receipt ||
    n.beneficiary != i.contract.creditor || !x.receipt.time.through n.issued) then .wrongWire
  else if ms.any (·.agency==Evidence.yes) && ms.any (·.agency==Evidence.no) then .conflict
  else if ms.any (·.agency==Evidence.unknown) then .unknown
  else if !ok i f ns t x then .inconsistent
  else if Recipient.arrives f x.receipt then .confirmed else .excluded

def audit (i : Dossier) (f : Recipient.File) (ns : List Finding) (u t : Moment) :=
  let xs := seen i.disbursements u
  f.bond==i.contract && f.transfers.isEmpty && chronological (times xs) &&
    Many.distinct (codes xs) && (side i u).all (ok i f ns t)

def Checked (i : Dossier) (f : Recipient.File) (ns : List Finding) (u t : Moment) :=
  let xs := seen i.disbursements u
  f.bond=i.contract ∧ f.transfers=[] ∧ Ordered (times xs) ∧
    Many.Distinct (codes xs) ∧ ∀ x∈side i u, Concordant i f ns t x

theorem audit_iff (i f ns u t) : audit i f ns u t=true ↔ Checked i f ns u t := by
  have nil (ys : List Recipient.Substitution) : ys.isEmpty=true ↔ ys=[] := by
    cases ys <;> simp [List.isEmpty]
  simp only [audit,Checked,chronological_iff,Many.distinct_iff,Bool.and_eq_true,
    beq_iff_eq,nil,List.all_eq_true,ok_iff,and_assoc]


theorem oldAudit {i f ns u t} (h : Agent.Checked i f ns u t) : Checked i f ns u t :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun x m => oldLine (h.2.2.2.2 x m)⟩

theorem sameInformation (i f ns ms u t)
    (h : ∀ x∈side i u, ∀ n, n ∈ visible ns t x ↔ n ∈ visible ms t x) :
    Checked i f ns u t ↔ Checked i f ms u t := by
  have one (x) (e : x∈side i u) : Concordant i f ns t x ↔ Concordant i f ms t x := by
    simp only [Concordant,h x e]
  constructor <;> intro a
  · exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,fun x m => (one x m).mp (a.2.2.2.2 x m)⟩
  · exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,fun x m => (one x m).mpr (a.2.2.2.2 x m)⟩

end Dogma.Cession.Policy.Insurance.Batch.Payee.Agent.Confirmations
