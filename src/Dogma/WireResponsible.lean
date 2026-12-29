import Dogma.WireAttributionLaw


set_option autoImplicit false
namespace Dogma.Cession.Policy.ClaimByWire.Coherent.Responsible
open Dogma.One.Injury.Title
open Insurance Insurance.Batch Insurance.Batch.Payee



def links (q : Input) :=
  (raw q).all fun a => q.notes.all fun n =>
    !(n.issued.through q.asOf && n.wire.uid == a.receipt.uid) || n.onEntry == a.uid
def Cross (q : Input) :=
  ∀ a ∈ raw q, ∀ n ∈ q.notes, n.issued.through q.asOf=true →
    n.wire.uid=a.receipt.uid → n.onEntry=a.uid
theorem links_iff (q) : links q=true ↔ Cross q := by
  simp only [links,Cross,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  apply forall_congr'; intro a
  apply forall_congr'; intro _
  apply forall_congr'; intro n
  apply forall_congr'; intro _
  cases e : n.issued.through q.asOf <;> by_cases f : n.wire.uid=a.receipt.uid <;> simp [e,f]

structure FindingOfDebt where
  event : Item Dogma.One.Injury.Event
  against : Bond
  known : Moment
  liable : Evidence

def civil : Origin → Bool
  | .previous .injury => false
  | _ => true

def attributed (x : Facts) (o : Origin) (f : FindingOfDebt) :=
  civil o && f.event==x.file.event && f.against==x.file.proof.against &&
    f.event.time.through f.known && f.known.through x.asOf && f.liable==.yes && x.file.proof.responsible==.yes
def Basis (x : Facts) (o : Origin) (f : FindingOfDebt) :=
  civil o=true ∧ f.event=x.file.event ∧ f.against=x.file.proof.against ∧
    f.event.time.through f.known=true ∧ f.known.through x.asOf=true ∧ f.liable=.yes ∧ x.file.proof.responsible=.yes
theorem attributed_iff (x o f) : attributed x o f=true ↔ Basis x o f := by
  simp [attributed,Basis,and_assoc]



def asClaim (x : Facts) (f : FindingOfDebt) : Facts :=
  {x with file:={x.file with event:={x.file.event with
    what:={x.file.event.what with actor:=f.against.debtor}}}}
def answers (v : Standard) (x : Facts) (o : Origin) (f : FindingOfDebt) :=
  if attributed x o f && links (sheet x o) then values v (asClaim x f) o else []

theorem answers_iff (v x o f r) : r ∈ answers v x o f ↔
    Basis x o f ∧ Cross (sheet x o) ∧
    Established (sheet (asClaim x f) o) ∧ Attached (sheet x o) ∧
    Passed v (sheet (asClaim x f) o) ∧
    Batch.Allowed (documents (sheet x o))
      (exposure x.file (underlying (asClaim x f) o)) (wires (sheet x o)) x.cut x.asOf r := by
  have iff (b : Bool) (rs : List Batch.Result) :
      r ∈ (if b then rs else []) ↔ b=true ∧ r∈rs := by cases b <;> simp
  simp only [answers,iff,Bool.and_eq_true,attributed_iff,links_iff,permitted,and_assoc]
  rfl

theorem projected {v x o f r} (h : r ∈ answers v x o f) :
    r ∈ values v (asClaim x f) o := by
  have t := (answers_iff ..).mp h
  exact (permitted ..).mpr t.2.2

theorem entry {v x o f r} (h : r ∈ answers v x o f)
    (a) (ha : a ∈ raw (sheet x o)) (n) (hn : n ∈ x.notes)
    (e : n.issued.through x.asOf=true)
    (m : n.onEntry=a.uid ∨ n.wire.uid=a.receipt.uid) :
    n.onEntry=a.uid ∧ n.loss=a.event ∧ n.wire=a.receipt ∧
      n.beneficiary=x.file.contract.creditor ∧ a.receipt.time.through n.issued=true := by
  obtain ⟨_,c,_,atd,_⟩ := (answers_iff ..).mp h
  have l := m.elim id (c a ha n hn e)
  exact ⟨l,atd a ha n ((visible_iff ..).mpr ⟨hn,l,e⟩)⟩

theorem parties {v x o f r} (h : r ∈ answers v x o f) :
    f.event=x.file.event ∧ f.against=x.file.proof.against ∧
    x.file.proof.against=underlying (asClaim x f) o ∧
    r.insurer.b.debtor=f.against.debtor ∧ r.original.b.debtor=f.against.debtor ∧
    r.insurer.b.creditor=x.file.contract.debtor ∧ r.original.b.creditor=x.file.event.what.affected ∧
    r.insurer.b.basis=f.against.basis ∧ r.insurer.b.source=f.against.source ∧
    r.insurer.b.key=f.against.key := by
  obtain ⟨_,ev,ag,_⟩ := ((answers_iff ..).mp h).1
  obtain ⟨_,p,_,_,z⟩ := (Batch.member ..).mp (batch (projected h))
  have t : x.file.proof.against=underlying (asClaim x f) o := p.1.1.2.1.2.2.1
  have k := ag.trans t
  refine ⟨ev,ag,t,?_⟩
  rw [←z]
  have q : (underlying (asClaim x f) o).creditor=x.file.event.what.affected := by
    cases o with
    | legal => rfl
    | previous a => cases a <;> rfl
  have d := congrArg Bond.debtor k.symm
  have b := congrArg Bond.basis k.symm
  have s := congrArg Bond.source k.symm
  have i := congrArg Bond.key k.symm
  exact ⟨d,d,rfl,q,b,s,i⟩

theorem balance {v x o f r} (h : r ∈ answers v x o f) :
    r.insurer.b.units+r.original.b.units=f.against.units ∧
    r.insurer.b.units≤r.received ∧ r.received≤x.file.contract.units := by
  have t := amounts (projected h)
  have b := parties h
  have k := b.2.1.trans b.2.2.1
  exact ⟨t.2.2.2.1.trans (congrArg Bond.units k.symm),t.2.2.2.2.2.1,t.2.1⟩
theorem transferred {v x o f r} (h : r ∈ answers v x o f) :
    r.insurer.b.units=(if r.covered && r.responsible then
      min f.against.units r.received else 0) ∧
    r.supported.credited=(if r.covered && r.responsible then
      min f.against.units r.proved else 0) := by
  have b := parties h
  have k := b.2.1.trans b.2.2.1
  have eq := congrArg Bond.units k.symm
  have t := (amounts (projected h)).2.2.2.2.2.2
  rw [eq] at t
  exact t

theorem sameActor (v x o f) (b : Basis x o f) (c : Cross (sheet x o))
    (a : f.against.debtor=x.file.event.what.actor) :
    answers v x o f=values v x o := by
  have eq : asClaim x f=x := by
    simp [asClaim,a]
  simp [answers,attributed_iff,links_iff,b,c,eq]

theorem incompatible (v x o f) (h : x.file.proof.responsible ≠ .yes ∨ f.liable ≠ .yes) :
    answers v x o f=[] := by
  rcases h with a|a <;> simp [answers,attributed,a]
end Dogma.Cession.Policy.ClaimByWire.Coherent.Responsible
