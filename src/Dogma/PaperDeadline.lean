import Dogma.PaperList



set_option autoImplicit false
namespace Dogma.Personal.Papers.Listing.Delay
open Transfer Transfer.Collateral

inductive Form where | ownText | separate (id : Key)
  deriving Repr, DecidableEq
structure Pact where
  id : Key
  parties : Person × Person
  form : Form
  agreed : Moment
  limit : Moment
  fixed : Option Nat
  effective : Evidence
  deriving Repr, DecidableEq
structure Allegation where
  basis : Key
  paper : Key
  atTime : Moment
  ordinary : Moment
  byWhom : Person
  against : Person
  net : Nat
  related : Evidence
  deriving Repr, DecidableEq

def asWritten (b : Case) (z : Result) (p : Pact) :=
  p.id=b.payment.i.id ∧
  Exceptions.pair b.payment.i.creditor b.payment.i.surety p.parties.1 p.parties.2=true ∧
  p.effective=.yes ∧ p.agreed.earlier z.date=true ∧ z.date.through p.limit=true ∧
  (∀ k, p.form=.separate k → k≠p.id)

def distinct (p : Pact) :=
  match p.form with
  | .ownText => true
  | .separate k => k != p.id

def applies (b : Case) (z : Result) (p : Pact) :=
  p.id==b.payment.i.id &&
  Exceptions.pair b.payment.i.creditor b.payment.i.surety p.parties.1 p.parties.2 &&
  p.effective==.yes && p.agreed.earlier z.date && z.date.through p.limit && distinct p

theorem applies_iff (b z p) : applies b z p=true ↔ asWritten b z p := by
  cases k : p.form <;> simp [applies,asWritten,distinct,k,and_assoc]

def rule (b : Case) (z : Result) (e : Allegation) (a : Option Pact) :=
  match a with
  | none => z.date.through e.ordinary
  | some p => applies b z p

def terms (e : Allegation) (a : Option Pact) : Default :=
  ⟨a.map Pact.limit,e.ordinary,a.bind Pact.fixed,e.net,e.related==.yes⟩
def AtIssue (b : Case) (z : Result) (e : Allegation) :=
  e.basis=b.payment.i.id ∧ e.byWhom=b.payment.i.surety ∧ e.against=b.payment.i.creditor ∧
  z.date.through e.atTime=true ∧ e.atTime.through b.cut=true ∧ (e.related=.yes ∨ e.related=.no)
instance (b z e) : Decidable (AtIssue b z e) := by unfold AtIssue; infer_instance

def unpaid (b : Case) (z : Result) (f : File) (es : List Visit) (e : Allegation) :=
  ((rest b z .quotation f es e.atTime).filter (fun p => p.id==e.paper)).length

def possible (b : Case) (f : File) (es : List Visit) (e : Allegation) (a : Option Pact) :=
  (dossier b .quotation f es).bind fun (z,r) =>
    match r with
    | .remaining ps =>
      if rule b z e a && decide (AtIssue b z e) && f.papers.any (fun p =>
          p.id==e.paper && relevant .quotation p.testifies)
      then some (ps,due (terms e a) e.atTime (unpaid b z f es e))
      else none
    | _ => none

theorem allowance (b f es e a ps n) : possible b f es e a=some (ps,n) ↔
    ∃ z, dossier b .quotation f es=some (z,.remaining ps) ∧ rule b z e a=true ∧
      AtIssue b z e ∧ (∃ p∈f.papers, p.id=e.paper ∧ relevant .quotation p.testifies=true) ∧
      due (terms e a) e.atTime (unpaid b z f es e)=n := by
  cases h : dossier b .quotation f es with
  | none => simp [possible,h]
  | some y =>
    obtain ⟨z,r⟩ := y
    cases r <;> simp [possible,h,Option.bind,List.any_eq_true,and_assoc]
    simp only [and_assoc,and_left_comm,and_comm]

theorem late (b f es e ps n) (pos : 0<n) :
    possible b f es e none=some (ps,n) ↔
    ∃ z, dossier b .quotation f es=some (z,.remaining ps) ∧ z.date.through e.ordinary=true ∧
      AtIssue b z e ∧ (∃ p∈f.papers, p.id=e.paper ∧ relevant .quotation p.testifies=true) ∧
      0<unpaid b z f es e ∧ e.ordinary.earlier e.atTime=true ∧ e.related=.yes ∧ e.net=n := by
  rw [allowance]
  refine exists_congr fun z => ?_
  rw [defaultLoss (terms e none) _ _ _ pos rfl]
  simp [terms,rule]
end Dogma.Personal.Papers.Listing.Delay
