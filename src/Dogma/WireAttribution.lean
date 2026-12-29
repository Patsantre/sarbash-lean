import Dogma.ClaimByWireHours



set_option autoImplicit false
namespace Dogma.Cession.Policy.ClaimByWire.Coherent
open Dogma.One.Injury.Title
open Insurance Insurance.Batch Insurance.Batch.Payee
open Liability (given codes)

inductive Standard where
  | each
  | joint
  deriving DecidableEq

def proofs (q : Input) (x : Tranche) := visible q.notes q.asOf x
def backed (q : Input) (x : Tranche) :=
  (proofs q x).any (fun n => Agent.line q.file q.authority [n] q.asOf x) &&
  (proofs q x).all (fun n => n.agency.allows (Recipient.arrives q.authority x.receipt))

def Backed (q : Input) (x : Tranche) :=
  (∃ n ∈ proofs q x, Agent.Leg q.file q.authority [n] q.asOf x) ∧
  ∀ n ∈ proofs q x, n.agency.allows (Recipient.arrives q.authority x.receipt)=true

theorem backed_iff (q x) : backed q x=true ↔ Backed q x := by
  simp only [backed,Backed,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,Agent.line_iff]

theorem conflict (q x n m) (u : n ∈ proofs q x) (v : m ∈ proofs q x)
    (a : n.agency=.yes) (b : m.agency=.no) : backed q x=false := by
  cases h : backed q x
  · rfl
  obtain ⟨_,p⟩ := (backed_iff ..).mp h
  have k := p n u
  have l := p m v
  cases r : Recipient.arrives q.authority x.receipt <;> simp [a,b,r,Evidence.allows] at k l

def strict (v : Standard) (q : Input) (x : Tranche) :=
  match v with
  | .each => Agent.Confirmations.ok q.file q.authority q.notes q.asOf x
  | .joint => backed q x
def Certified (v : Standard) (q : Input) (x : Tranche) : Prop :=
  match v with
  | .each => Agent.Confirmations.Concordant q.file q.authority q.notes q.asOf x
  | .joint => Backed q x
theorem line (v q x) : strict v q x=true ↔ Certified v q x := by
  cases v
  · exact Agent.Confirmations.ok_iff ..
  · exact backed_iff ..

def audit (v : Standard) (q : Input) :=
  q.authority.bond==q.file.contract && q.authority.transfers.isEmpty &&
    chronological (times (raw q)) && Many.distinct (codes (raw q)) &&
    (side q.file q.cut).all (strict v q)

def Passed (v : Standard) (q : Input) :=
  q.authority.bond=q.file.contract ∧ q.authority.transfers=[] ∧
  Ordered (times (raw q)) ∧ Many.Distinct (codes (raw q)) ∧
  ∀ x ∈ side q.file q.cut, Certified v q x
theorem audit_iff (v q) : audit v q=true ↔ Passed v q := by
  have nil (ys : List Recipient.Substitution) : ys.isEmpty=true ↔ ys=[] := by
    cases ys <;> simp [List.isEmpty]
  simp only [audit,Passed,chronological_iff,Many.distinct_iff,Bool.and_eq_true,beq_iff_eq,
    nil,line,List.all_eq_true,and_assoc]




structure Facts where
  file : Dossier
  cert : Certificate
  authority : Recipient.File
  notes : List Finding
  cut : Moment
  asOf : Moment

inductive Origin where
  | previous (t : Title)
  | legal (source key : Key)

def facts (q : Input) : Facts := ⟨q.file,q.cert,q.authority,q.notes,q.cut,q.asOf⟩
def sheet (x : Facts) (o : Origin) : Input :=
  let t := match o with
    | .previous a => a
    | .legal s k => .contract s k
  ⟨x.file,t,x.cert,x.authority,x.notes,x.cut,x.asOf⟩
def underlying (x : Facts) (o : Origin) :=
  match o with
  | .previous _ => debt (sheet x o)
  | .legal _ _ => {debt (sheet x o) with basis:=.statute}

def exposureOf (x : Facts) (o : Origin) := exposure x.file (underlying x o)
def values (v : Standard) (x : Facts) (o : Origin) :=
  let q := sheet x o
  if titleOK q && checkLinks q && audit v q then
    Batch.answers (documents q) (exposureOf x o) (wires q) x.cut x.asOf
  else []

theorem previous (q) : values .each (facts q) (.previous q.title)=ClaimByWire.values q := rfl

theorem permitted (v x o r) : r ∈ values v x o ↔
    Established (sheet x o) ∧ Attached (sheet x o) ∧ Passed v (sheet x o) ∧
    Batch.Allowed (documents (sheet x o)) (exposureOf x o) (wires (sheet x o)) x.cut x.asOf r := by
  have choose (p : Bool) (xs : List Batch.Result) :
      r ∈ (if p then xs else []) ↔ p=true ∧ r ∈ xs := by cases p <;> simp
  simp only [values,choose,Bool.and_eq_true,titleOK_iff,checkLinks_iff,
    audit_iff,Batch.answers_iff,and_assoc]
end Dogma.Cession.Policy.ClaimByWire.Coherent
