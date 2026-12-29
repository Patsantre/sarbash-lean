import Dogma.InsurerConfirmationsLaw





set_option autoImplicit false
namespace Dogma.Cession.Policy.ClaimByWire
open Dogma.One.Injury.Title
open Insurance Insurance.Batch Insurance.Batch.Payee

inductive Title where
  | injury
  | contract (source key : Key)
  deriving Repr, DecidableEq

structure Input where
  file : Dossier
  title : Title
  cert : Certificate
  authority : Recipient.File
  notes : List Finding
  cut : Moment
  asOf : Moment



def debt (q : Input) : Bond :=
  let i := q.file
  let b := liquid (content i.event) i.assessment
  match q.title with
  | .injury => b
  | .contract src key => {b with basis:=.agreement, source:=src, key:=key}

def claim (q : Input) := exposure q.file (debt q)
def documents (q : Input) := Damage.documents q.file q.cert
def raw (q : Input) := seen q.file.disbursements q.cut
def wires (q : Input) := Agent.feed q.authority q.file.disbursements



def titleOK (q : Input) : Bool :=
  let i := q.file
  i.event.what.interest == i.interest.subject && i.interest.legal == .ordinary &&
  match q.title with
  | .injury => value i.event i.holder q.cut (some i.assessment) == some (debt q)
  | .contract _ _ =>
    i.holder.interest == i.event.what.interest && i.holder.holder == i.event.what.affected &&
    i.holder.asOf == i.event.time && fits (content i.event) i.assessment q.cut

def Established (q : Input) : Prop :=
  let i := q.file
  i.interest.legal = .ordinary ∧
  match q.title with
  | .injury => Priced i q.cut (debt q)
  | .contract _ _ =>
    i.event.what.interest = i.interest.subject ∧ i.holder.interest = i.event.what.interest ∧
    i.holder.holder = i.event.what.affected ∧ i.holder.asOf = i.event.time ∧
    Determined (content i.event) i.assessment q.cut

theorem titleOK_iff (q) : titleOK q = true ↔ Established q := by
  unfold titleOK Established
  dsimp only
  cases q.title <;> simp only [Bool.and_eq_true,beq_iff_eq,matching,fits_iff] <;>
    simp only [and_assoc,and_left_comm,and_comm]



def matchesWire (q : Input) (x : Tranche) (n : Finding) :=
  n.loss == x.event && n.wire == x.receipt && n.beneficiary == q.file.contract.creditor &&
    x.receipt.time.through n.issued

def Attached (q : Input) :=
  ∀ x ∈ raw q, ∀ n ∈ visible q.notes q.asOf x, n.loss=x.event ∧ n.wire=x.receipt ∧
    n.beneficiary=q.file.contract.creditor ∧ x.receipt.time.through n.issued=true

def checkLinks (q : Input) :=
  (raw q).all fun x => (visible q.notes q.asOf x).all (matchesWire q x)

theorem checkLinks_iff (q) : checkLinks q=true ↔ Attached q := by
  simp only [checkLinks,Attached,matchesWire,List.all_eq_true,Bool.and_eq_true,
    beq_iff_eq,and_assoc]

def Cleared (q : Input) :=
  Established q ∧ Attached q ∧
    Agent.Confirmations.Checked q.file q.authority q.notes q.cut q.asOf

def clear (q : Input) :=
  titleOK q && checkLinks q &&
    Agent.Confirmations.audit q.file q.authority q.notes q.cut q.asOf

theorem clear_iff (q) : clear q=true ↔ Cleared q := by
  simp only [clear,Cleared,Bool.and_eq_true,titleOK_iff,checkLinks_iff,
    Agent.Confirmations.audit_iff,and_assoc]



def values (q : Input) : List Batch.Result :=
  if clear q then Batch.answers (documents q) (claim q) (wires q) q.cut q.asOf else []

def Entitled (q : Input) (r : Batch.Result) :=
  Cleared q ∧ Batch.Allowed (documents q) (claim q) (wires q) q.cut q.asOf r

theorem values_iff (q r) : r ∈ values q ↔ Entitled q r := by
  unfold values Entitled
  rw [← clear_iff,← Batch.answers_iff]
  split <;> simp_all

theorem possible_iff (q) : (∃ r, r ∈ values q) ↔
    Cleared q ∧ q.cut.through q.asOf=true ∧
    Fit (documents q) (claim q) (seen (wires q) q.cut) q.cut := by
  rw [← clear_iff,← Batch.possible_iff]
  unfold values
  split <;> simp_all

theorem rights_iff (q old new k) :
    (∃ r ∈ values q, r.covered=true ∧ r.responsible=true ∧ r.original=old ∧
      r.insurer=new ∧ r.supported.credited=k) ↔
    Cleared q ∧ q.cut.through q.asOf=true ∧
    Fit (documents q) (claim q) (seen (wires q) q.cut) q.cut ∧
    q.file.applicable.allows true=true ∧ q.file.proof.responsible.allows true=true ∧
    old=reduced (claim q) ((debt q).units-Liability.given (seen (wires q) q.cut)) ∧
    new=acquire (claim q) (min (debt q).units (Liability.given (seen (wires q) q.cut))) ∧
    k=min (debt q).units (Liability.given (documented q.asOf (seen (wires q) q.cut))) := by
  have link (r) : r ∈ values q ↔ Cleared q ∧
      r ∈ Batch.answers (documents q) (claim q) (wires q) q.cut q.asOf := by
    rw [values_iff,Batch.answers_iff]; rfl
  have law := Batch.rights_iff (documents q) (claim q) (wires q) q.cut q.asOf old new k
  constructor
  · rintro ⟨r,h,a⟩
    obtain ⟨c,m⟩ := (link r).mp h
    exact ⟨c,law.mp ⟨r,m,a⟩⟩
  · rintro ⟨c,w⟩
    obtain ⟨r,m,a⟩ := law.mpr w
    exact ⟨r,(link r).mpr ⟨c,m⟩,a⟩



theorem injury_iff (q r) (h : q.title=.injury) :
    r ∈ values q ↔ Attached q ∧
      r ∈ (Agent.Confirmations.read q.file q.cert q.authority q.notes q.cut q.asOf).values := by
  rw [values_iff,Agent.Confirmations.outputs]
  unfold Entitled Cleared Established
  simp only [h]
  constructor
  · rintro ⟨⟨⟨a,p⟩,l,c⟩,m⟩
    exact ⟨l,debt q,c,p,a,m⟩
  · rintro ⟨l,b,c,p,a,m⟩
    have eq : b=debt q := by simp only [debt,h]; exact p.2.2.1
    subst b
    exact ⟨⟨⟨a,p⟩,l,c⟩,m⟩

end Dogma.Cession.Policy.ClaimByWire
