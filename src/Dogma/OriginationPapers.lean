import Dogma.PaperList
import Dogma.SecondarySuretyFlow


set_option autoImplicit false
namespace Dogma.Personal.Papers.Listing.Bundle
open Transfer Transfer.Collateral Transfer.SuretyOutcome

def unpaid (c : Cover) (a : Joint) :=
  c.original.units - volume c.original a.actual.time a.previous

def account (c : Cover) (a : Joint) (n : Nat) : Case :=
  ⟨c.reading,fund c a.actual n,items n,SuretyOutcome.split a.actual n,c.rules,a.cut⟩

theorem fromTitle (c a z) (h : joint c a=some z) :
    titleOf (account c a (unpaid c a))=some z ∧
    z.successor={c.original with creditor:=c.i.surety,units:=min (unpaid c a) a.actual.what.units} ∧
    z.held+z.successor.units=unpaid c a ∧ z.terms=c.terms ∧ z.date=a.actual.time ∧
    Recorded c a ∧ ∃ n, Received c.original a.actual.time a.previous n ∧
       z.held+z.successor.units+n=c.original.units := by
  have r := ((solidary ..).mp h).1
  have k : post c a.actual (unpaid c a) a.cut=some z := by
    simpa only [joint, (journal ..).mpr r, if_true,unpaid] using h
  obtain ⟨eq,pos,sum,terms,when,_⟩ := intact k
  refine ⟨?_,eq,sum,terms,when,r,_,(received_iff ..).mp rfl,?_⟩
  · unfold post at k
    split at k
    · exact k
    contradiction
  · unfold unpaid at sum
    omega

structure HandOver where
  giver : Person
  recipient : Person
  basis : Key
  receipt : Key
  contents : List Sheet
  deriving Repr, DecidableEq
abbrev Packet := Item HandOver

def packages (c : Cover) (a : Joint) (es : List Packet) :=
  es.filter fun e => e.time.through a.cut && e.deal==c.original.deal

def filing (c : Cover) (a : Joint) (v : Viewpoint) (f : File) (es : List Packet) :=
  let b := account c a c.original.units
  let xs := packages c a es
  valid b v f [] && Trace.ordered xs && EventKeys.disjoint xs (a.actual::a.previous)

def delivered (c : Cover) (a : Joint) (p : Sheet) (e : Packet) :=
  e.what.giver=c.i.creditor ∧ e.what.recipient=c.i.surety ∧
  e.what.basis=c.i.id ∧ e.what.receipt=a.actual.uid ∧
  p∈e.what.contents ∧ a.actual.time.earlier e.time=true

instance (c a p e) : Decidable (delivered c a p e) := by unfold delivered; infer_instance

def unissued (c : Cover) (a : Joint) (v : Viewpoint) (f : File) (es : List Packet) :=
  (required v f).filter (fun p => !((packages c a es).any (fun e => decide (delivered c a p e))))

def inventory (c : Cover) (a : Joint) (v : Viewpoint) (f : File) (es : List Packet) :=
  let b := account c a (unpaid c a)
  match clause b .documents with
  | none => Status.openFacts
  | some false => .changed
  | some true =>
    if filing c a v f es then .remaining (unissued c a v f es) else .openFacts

def read (c : Cover) (a : Joint) (v : Viewpoint) (f : File) (es : List Packet) :=
  (joint c a).map fun z => (z,inventory c a v f es)

theorem receipt (c a v f es p) :
    p∈unissued c a v f es ↔ p∈f.papers ∧ relevant v p.testifies=true ∧
      ¬∃ e∈es, e.time.through a.cut=true ∧ e.deal=c.original.deal ∧ delivered c a p e := by
  have flip (x : Bool) : (!x)=true ↔ ¬x=true := by cases x <;> decide
  simp only [unissued,required,List.mem_filter,flip,List.any_eq_true]
  simp [packages,List.mem_filter,and_assoc,not_and]

theorem confirmation (c a v f es z ps) :
    read c a v f es=some (z,.remaining ps) ↔
      Recorded c a ∧ (∃ n,Received c.original a.actual.time a.previous n ∧
        Effective c a.actual (c.original.units-n) a.cut z) ∧
      clause (account c a (unpaid c a)) .documents=some true ∧
      filing c a v f es=true ∧ unissued c a v f es=ps := by
  rw [← and_assoc,← and_assoc,← and_assoc,← solidary]
  cases h : joint c a <;> cases k : clause (account c a (unpaid c a)) .documents with
  | none => simp [read,h,inventory,k]
  | some b =>
    cases b <;> cases d : filing c a v f es <;> simp [read,h,inventory,k,d,and_assoc]

theorem allSheets (c a v f es z) :
    read c a v f es=some (z,.remaining []) ↔
      joint c a=some z ∧ clause (account c a (unpaid c a)) .documents=some true ∧
      filing c a v f es=true ∧
      ∀ p∈f.papers, relevant v p.testifies=true →
       ∃ e∈es, e.time.through a.cut=true ∧ e.deal=c.original.deal ∧ delivered c a p e := by
  rw [confirmation,solidary,and_assoc]
  have empty : unissued c a v f es=[] ↔
      ∀ p∈f.papers, relevant v p.testifies=true →
        ∃ e∈es, e.time.through a.cut=true ∧ e.deal=c.original.deal ∧ delivered c a p e := by
    constructor
    · intro nil p mem rel
      by_cases e : ∃ x∈es, x.time.through a.cut=true ∧ x.deal=c.original.deal ∧ delivered c a p x
      · exact e
      have bad := (receipt ..).mpr ⟨mem,rel,e⟩
      rw [nil] at bad
      contradiction
    · intro each
      cases eq : unissued c a v f es with
      | nil => rfl
      | cons p tail =>
        have u : p∈unissued c a v f es := eq.symm ▸ List.mem_cons_self ..
        obtain ⟨m,n,k⟩ := (receipt ..).mp u
        exact (k (each p m n)).elim
  rw [empty]
end Dogma.Personal.Papers.Listing.Bundle
