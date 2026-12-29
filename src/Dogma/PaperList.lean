import Dogma.PapersInventory
import Dogma.PledgeReview
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Personal.Papers.Listing
open Transfer Transfer.Collateral

inductive Subject where
  | main | extra (key : Key) | surety (key : Key) | receipt | endorsement
  deriving Repr, DecidableEq
structure Sheet where
  id : Key
  edition : Key
  debt : Bond
  testifies : Subject
  deriving Repr, DecidableEq
structure File where
  papers : List Sheet
  complete : Evidence
  deriving Repr, DecidableEq
structure Hand where
  giver : Person
  recipient : Person
  basis : Key
  receipt : Key
  paper : Sheet
  deriving Repr, DecidableEq
abbrev Visit := Item Hand

inductive Viewpoint where | quotation | exposition | printed
  deriving Repr, DecidableEq

def matching (b : Case) (s : Sheet) :=
  s.debt==b.payment.primary.b && match s.testifies with
  | .main => true
  | .extra k => b.payment.primary.terms.security==some k
  | .surety k => b.payment.i.id==k
  | _ => false

def relevant (v : Viewpoint) : Subject → Bool
  | .main => decide (v≠.printed)
  | .extra _ => decide (v=.exposition)
  | .surety _ => decide (v=.printed)
  | _ => false

def required (v : Viewpoint) (f : File) := f.papers.filter (fun p => relevant v p.testifies)
def visible (b : Case) (es : List Visit) (t : Moment) :=
  es.filter fun e => e.time.through t && e.deal==b.payment.primary.b.deal
def proper (b : Case) (z : Result) (p : Sheet) (e : Visit) :=
  e.what.giver=b.payment.i.creditor ∧ e.what.recipient=b.payment.i.surety ∧
  e.what.basis=b.payment.i.id ∧ e.what.receipt=b.payment.paid.delivery.uid ∧
  e.what.paper=p ∧ z.date.earlier e.time=true
instance (b z p e) : Decidable (proper b z p e) := by unfold proper; infer_instance

def rest (b : Case) (z : Result) (v : Viewpoint) (f : File) (es : List Visit) (t : Moment) :=
  (required v f).filter (fun p => !((visible b es t).any (fun e => decide (proper b z p e))))

theorem missing (b z v f es t p) :
    p∈rest b z v f es t ↔ p∈f.papers ∧ relevant v p.testifies=true ∧
    ¬∃ e∈es, e.time.through t=true ∧ e.deal=b.payment.primary.b.deal ∧ proper b z p e := by
  have flip (x : Bool) : (!x)=true ↔ ¬x=true := by cases x <;> decide
  simp only [rest,required,List.mem_filter,flip,List.any_eq_true]
  simp [visible,List.mem_filter,and_assoc,not_and]

def valid (b : Case) (v : Viewpoint) (f : File) (es : List Visit) :=
  f.complete==.yes && EventKeys.distinct (f.papers.map Sheet.id) &&
  f.papers.all (matching b) && decide (required v f≠[]) &&
  Trace.ordered (visible b es b.cut) &&
  (visible b es b.cut).all (fun e => e.uid != b.payment.paid.delivery.uid)

inductive Status where | openFacts | changed | remaining (s : List Sheet)
  deriving Repr, DecidableEq

def evaluate (b : Case) (z : Result) (v : Viewpoint) (f : File) (es : List Visit) :=
  match clause b .documents with
  | none => Status.openFacts
  | some false => .changed
  | some true =>
    if valid b v f es then .remaining (rest b z v f es b.cut) else .openFacts

def dossier (b : Case) (v : Viewpoint) (f : File) (es : List Visit) :=
  (titleOf b).map fun z => (z,evaluate b z v f es)

theorem preserved (b v f es) : (dossier b v f es).map Prod.fst=titleOf b := by
  cases h : titleOf b <;> simp [dossier,h]

theorem known (b v f es z ps) : dossier b v f es=some (z,.remaining ps) ↔
    titleOf b=some z ∧ clause b .documents=some true ∧ valid b v f es=true ∧
    rest b z v f es b.cut=ps := by
  cases h : titleOf b with
  | none => simp [dossier,h]
  | some r =>
    by_cases k : r=z
    · subst r
      cases q : clause b .documents with
      | none => simp [dossier,h,evaluate,q]
      | some l =>
        cases l <;> cases p : valid b v f es <;> simp [dossier,h,evaluate,q,p]
    · simp [dossier,h,k]

theorem every (b v f es z) : dossier b v f es=some (z,.remaining []) ↔
    titleOf b=some z ∧ clause b .documents=some true ∧ valid b v f es=true ∧
    ∀ p∈f.papers, relevant v p.testifies=true →
      ∃ e∈es, e.time.through b.cut=true ∧ e.deal=b.payment.primary.b.deal ∧ proper b z p e := by
  rw [known]
  have h (xs : List Sheet) : xs=[] ↔ ∀ p, p∉xs := by
    cases xs with
    | nil => simp
    | cons p ps => exact iff_of_false (by intro h;cases h) (fun k => k _ (List.mem_cons_self ..))
  simp [h (rest b z v f es b.cut),missing]
end Dogma.Personal.Papers.Listing
