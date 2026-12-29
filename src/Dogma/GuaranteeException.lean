import Dogma.GuaranteePermission



set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.Inside
open Guarantee.Ledger (Payment)
structure File where
  document : Reliance.Delivery
  face : Nat
  issuance : Cost.Pact
  request : Call.Request
  stamps : List Review.Appearance
  paid : Item Payment
  grants : List Grant
  cut : Moment
  complete : Evidence

def text (x : File) := x.document.sent.text
def rule (x : File) := x.document.sent.filing
def inspect (x : File) : Review.Inquiry :=
  let d := x.document.sent
  ⟨d.text,d.filing,d.text.secured,x.face,x.stamps,d.filing.required.map (·.kind),
    d.since,d.text.last,Call.Bundle.time d.filing x.request⟩

def belongs (x : File) :=
  x.issuance.id==(text x).id && x.issuance.bank==(text x).parties.guarantor &&
  x.issuance.obligor==(text x).parties.principal &&
  three (text x).parties && Unified.monetary (text x).object &&
  (text x).quantity==.fixed x.face && x.document.laterDay.isNone
def actual (x : File) :=
  belongs x && Call.Bundle.ready x.document x.request x.face &&
  Reliance.result x.document x.paid.time silent==some (Intake.Result.nominal x.face) &&
  linked (text x) (rule x) x.request x.paid x.cut &&
  x.paid.uid != x.request.main.demand && decide (x.paid.what.units≤x.request.requested)
def missing (x : File) :=
  Call.written x.request && Call.mentions x.request &&
  x.request.main.annexes.isEmpty && !(rule x).required.isEmpty
def good (x : File) :=
  (Unified.withInspection (inspect x) x.request x.paid x.cut).isSome
def proper (x : File) :=
  Unified.fullFile (inspect x) x.request=true ∧
  Unified.Conditions (inspect x) x.request x.paid x.cut

theorem good_iff (x) : good x=true ↔ proper x := by
  unfold good
  have z := Unified.inspection_iff (inspect x) x.request x.paid x.cut
    (x.face-x.paid.what.units,x.request.requested-x.paid.what.units,x.paid.what.units)
  cases h : Unified.withInspection (inspect x) x.request x.paid x.cut with
  | none =>
    have m : ¬proper x := fun q => by
      have a := z.mpr ⟨q.1,q.2,rfl⟩
      rw [h] at a
      contradiction
    simp [m]
  | some a =>
    have m := (Unified.inspection_iff ..).mp h
    exact iff_of_true rfl ⟨m.1,m.2.1⟩

theorem missing_iff (x) : missing x=true ↔
    Call.written x.request=true ∧ Call.mentions x.request=true ∧ x.request.main.annexes=[] ∧
      (rule x).required≠[] := by
  cases h : x.request.main.annexes <;> cases k : (rule x).required <;>
    simp [missing,h,k,List.isEmpty,and_assoc]

theorem incompatible (x) (h : missing x=true) : good x=false := by
  obtain ⟨_,_,e,p⟩ := (missing_iff ..).mp h
  rw [←Bool.not_eq_true,good_iff]
  intro a
  have j : Call.paperwork (text x) (rule x) x.request=true := a.2.1.2.2.1
  cases w : (rule x).required
  · exact p w
  · simp [Call.paperwork,w,e] at j

def approved (v : Approach) (x : File) :=
  let g := text x
  let e := x.paid
  match v with
  | .internal => false
  | .atPayment => decide (e.what.units≤permits g e .performance e.time .approval x.grants)
  | .both => decide (e.what.units≤permits g e .performance x.cut .approval x.grants)

def coverage (x : File) :=
  if good x then
    if credit x.issuance.term .statutory x.issuance.price then x.paid.what.units else 0
  else part (text x) x.paid .performance x.cut .common x.grants


def settled (x : File) := x.complete==Evidence.yes && x.grants.all (fun a => a.effective != .unknown)
theorem settled_iff (x) : settled x=true ↔ x.complete=.yes ∧ ∀ a ∈ x.grants,a.effective≠.unknown := by
  simp [settled,List.all_eq_true]

def report (x : File) (v : Approach) :=
  if actual x && settled x && (good x || missing x) then
    some (good x,good x || approved v x,coverage x)
  else none

theorem defect (x v b n) : report x v=some (false,b,n) ↔
    actual x=true ∧ settled x=true ∧ missing x=true ∧ approved v x=b ∧
    part (text x) x.paid .performance x.cut .common x.grants=n := by
  cases w : good x
  · simp [report,coverage,w,and_assoc]
  · have u : missing x=false := by
      cases h : missing x
      · rfl
      · have e := incompatible _ h; rw [w] at e;contradiction
    simp [report,w,u]

theorem ordinary (x v b n) : report x v=some (true,b,n) ↔
    actual x=true ∧ settled x=true ∧ proper x ∧ b=true ∧
    ((x.issuance.term=.insurance ∧ n=0) ∨ (x.issuance.term≠.insurance ∧ n=x.paid.what.units)) := by
  cases w : good x <;> cases h : x.issuance.term <;> cases b <;>
    simp [report,coverage,credit,h,w,←good_iff,and_assoc,eq_comm (a:=n)]

theorem exception_iff {x v b m} (p : report x v=some (false,b,m)) (n : Nat) (z : 0<n) :
    n≤m ↔ n≤x.paid.what.units ∧
      ∃ a ∈ x.grants, ∃ s, Covers (text x) x.paid .performance x.cut s n a := by
  obtain ⟨_,_,_,_,rfl⟩ := (defect ..).mp p
  rw [part_iff _ _ _ _ _ _ _ z]
  simp only [true_or,true_and]
  constructor
  · rintro ⟨u,⟨a,i,c⟩|⟨a,i,c⟩⟩
    · exact ⟨u,a,i,.agreement,c⟩
    · exact ⟨u,a,i,.approval,c⟩
  · rintro ⟨u,a,i,s,h⟩
    cases s
    · exact ⟨u,.inl ⟨a,i,h⟩⟩
    · exact ⟨u,.inr ⟨a,i,h⟩⟩

theorem bound {x v a b m} (p : report x v=some (a,b,m)) :
    m≤x.paid.what.units ∧ x.paid.what.units≤x.request.requested ∧ x.request.requested≤x.face := by
  have w : actual x=true ∧ m≤x.paid.what.units := by
    cases a
    · obtain ⟨u,_,_,_,rfl⟩ := (defect ..).mp p
      exact ⟨u,atMost ..⟩
    · obtain ⟨u,_,_,_,⟨_,rfl⟩|⟨_,rfl⟩⟩ := (ordinary ..).mp p <;> exact ⟨u,by omega⟩
  have k := w.1
  simp only [actual,Bool.and_eq_true,decide_eq_true_eq,Call.Bundle.ready_iff] at k
  exact ⟨w.2,k.2,k.1.1.1.1.2.2.2.2.2.2.2⟩

end Dogma.Guarantee.Recourse.Inside
