import Dogma.InsuranceBatchJoint
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Cession.Policy.Insurance.Batch.Payee
open Liability
open Dogma.One.Injury.Title



structure Finding where
  onEntry : Key
  loss : Key
  wire : Item Delivery
  beneficiary : Person
  issued : Moment
  agency : Evidence
  deriving Repr, DecidableEq

def visible (ns : List Finding) (t : Moment) (x : Tranche) :=
  ns.filter fun n => n.onEntry==x.uid && n.issued.through t

def exclusion (p : Person) (ns : List Finding) (t : Moment) (x : Tranche) :=
  match visible ns t x with
  | [n] =>
    n.loss==x.event && n.wire==x.receipt && n.beneficiary==p &&
    x.receipt.time.through n.issued && n.agency==Evidence.no
  | _ => false

def Excluded (p : Person) (ns : List Finding) (t : Moment) (x : Tranche) :=
  ∃ n, visible ns t x=[n] ∧ n.loss=x.event ∧ n.wire=x.receipt ∧ n.beneficiary=p ∧
    x.receipt.time.through n.issued=true ∧ n.agency=.no

theorem visible_iff (ns t x n) :
    n ∈ visible ns t x ↔ n∈ns ∧ n.onEntry=x.uid ∧ n.issued.through t=true := by
  simp [visible,List.mem_filter]

theorem exclusion_iff (p ns t x) : exclusion p ns t x=true ↔ Excluded p ns t x := by
  unfold exclusion Excluded
  cases h : visible ns t x with
  | nil => simp
  | cons n ns =>
    cases ns <;> simp [and_assoc]

theorem exactMark {p ns t x} (h : Excluded p ns t x) :
    ∃ n∈ns, n.onEntry=x.uid ∧ n.loss=x.event ∧ n.wire=x.receipt ∧ n.beneficiary=p ∧
      x.receipt.time.through n.issued=true ∧ n.issued.through t=true ∧ n.agency=.no := by
  obtain ⟨n,m,u,v,b,e,k⟩ := h
  obtain ⟨w,g,q⟩ := (visible_iff ns t x n).mp (by rw [m]; exact .head _)
  exact ⟨n,w,g,u,v,b,e,q,k⟩

def toHolder (p : Person) (x : Tranche) := x.receipt.what.recipient==p
def keep (p : Person) (xs : List Tranche) := xs.filter (toHolder p)
def others (p : Person) (xs : List Tranche) := xs.filter (fun x => !toHolder p x)

theorem keep_iff (p xs x) :
    x∈keep p xs ↔ x∈xs ∧ x.receipt.what.recipient=p := by
  simp [keep,toHolder,List.mem_filter]

theorem others_iff (p xs x) :
    x∈others p xs ↔ x∈xs ∧ x.receipt.what.recipient≠p := by
  simp [others,toHolder,List.mem_filter]

theorem sums (p xs) : given (keep p xs)+given (others p xs)=given xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keep others at *
    cases h : toHolder p x <;> simp [List.filter,h,given] <;> omega

theorem directSame (b : Bond) (x : Tranche) (h : x.receipt.what.recipient≠b.creditor) :
    b.direct x.receipt=false := by
  simp [Bond.direct,h]

theorem volumeSame (b : Bond) (u : Moment) (xs : List Tranche) :
    volume b u (xs.map Tranche.receipt) =
      volume b u ((keep b.creditor xs).map Tranche.receipt) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keep at *
    by_cases h : x.receipt.what.recipient=b.creditor
    · have k : toHolder b.creditor x=true := by simp [toHolder,h]
      simp only [List.filter_cons,k,if_true,List.map_cons,volume,ih]
    · have k : toHolder b.creditor x=false := by simp [toHolder,h]
      simp [List.filter,k,volume,directSame b x h,ih]

theorem receipt_iff (b u xs n) :
    Dogma.Received b u (xs.map Tranche.receipt) n ↔
    Dogma.Received b u ((keep b.creditor xs).map Tranche.receipt) n := by
  rw [←received_iff,←received_iff,volumeSame b u xs]

theorem seen_keep (p xs u) : seen (keep p xs) u=keep p (seen xs u) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keep seen at *
    cases h : toHolder p x <;> cases g : x.receipt.time.through u <;>
      simp [List.filter,h,g,ih]

theorem document_keep (p xs t) : documented t (keep p xs)=keep p (documented t xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keep documented at *
    cases h : toHolder p x <;> cases g : x.known.through t <;>
      simp [List.filter,h,g,ih]

end Dogma.Cession.Policy.Insurance.Batch.Payee
