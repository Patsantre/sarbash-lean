import Dogma.PacketVerdict




set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Dogma.Guarantee.PacketVerdict
open Recourse
open Recourse.Inside (File text rule Grant Covers part actual)
open Recourse.Inside.Copy (resolved)
open Recourse.Inside.Copy.Inventory (leaves put sameAct)
open Call.Bundle.Revision (Closed)

structure Balance where
  claim : Nat
  retained : Nat
  deriving DecidableEq, Repr



inductive Expense where
  | principal
  | own (scope : ExceptionScope)
  deriving DecidableEq, Repr

def units (x : File) := x.paid.what.units

def exceptional (x : File) (k : TypeOfPayment) (s : ExceptionScope) :=
  part (text x) x.paid k x.cut s x.grants

def amount (x : File) (k : Expense) (accepted : Bool) : Nat :=
  match k with
  | .principal =>
    if accepted then
      if credit x.issuance.term .statutory x.issuance.price then units x else 0
    else exceptional x .performance .common
  | .own s => exceptional x .sanction s

def balance (x : File) (k : Expense) (b : Bool) : Balance :=
  ⟨amount x k b, units x - amount x k b⟩



def settle (x : File) (k : Expense) : Option Balance :=
  if actual x && resolved x then (judge x).map (balance x k) else none

def view (x : File) (k : Expense) := (judge x, settle x k)

theorem paid (x : File) (h : actual x = true) :
    Ledger.applyTo (text x) x.request.main.demand x.cut x.paid = true ∧
    0 < units x ∧ units x ≤ x.request.requested ∧ x.request.requested ≤ x.face ∧
    x.paid.uid ≠ x.request.main.demand ∧
    ∃ t, Review.arrived x.request = some t ∧ (Review.point t).earlier x.paid.time = true := by
  simp only [actual,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨_,a⟩,_⟩,l⟩,u⟩,n⟩ := h
  obtain ⟨p,_,_,_,_,_,_,m,t,w,_,i⟩ := (linked_iff ..).mp l
  exact ⟨p,m,n,((Call.Bundle.ready_iff ..).mp a).2.2.2.2.2.2,u,t,w,i⟩

theorem split (x : File) (k : Expense) (b : Bool) :
    (balance x k b).claim + (balance x k b).retained = units x := by
  have h : amount x k b ≤ units x := by
    cases k with
    | own s => exact Inside.atMost ..
    | principal =>
      cases b
      · exact Inside.atMost ..
      · simp only [amount,if_true]
        split <;> omega
  simp only [balance]
  omega



def Basis (x : File) (k : Expense) (b : Bool) (n : Nat) : Prop :=
  match k with
  | .principal =>
    if b then x.issuance.term ≠ .insurance
    else (∃ a ∈ x.grants, Covers (text x) x.paid .performance x.cut .agreement n a) ∨
         (∃ a ∈ x.grants, Covers (text x) x.paid .performance x.cut .approval n a)
  | .own s =>
    (∃ a ∈ x.grants, Covers (text x) x.paid .sanction x.cut .agreement n a) ∨
      (s = .common ∧ ∃ a ∈ x.grants, Covers (text x) x.paid .sanction x.cut .approval n a)

theorem threshold (x : File) (k : Expense) (b : Bool) (n : Nat) (pos : 0 < n) :
    n ≤ amount x k b ↔ n ≤ units x ∧ Basis x k b n := by
  cases k with
  | own s =>
    simp [amount,exceptional,Inside.part_iff _ _ _ _ _ _ _ pos,Basis,units]
  | principal =>
    cases b with
    | false =>
      simp [amount,exceptional,Inside.part_iff _ _ _ _ _ _ _ pos,Basis,units]
    | true =>
      cases e : x.issuance.term <;> simp [amount,credit,Basis,e,Nat.ne_of_gt pos]

def Entitled (x : File) (k : Expense) (b : Bool) (z : Balance) : Prop :=
  z.claim + z.retained = units x ∧
  ∀ n, 0 < n → (n ≤ z.claim ↔ n ≤ units x ∧ Basis x k b n)

theorem exactBalance (x : File) (k : Expense) (b : Bool) (z : Balance) :
    balance x k b = z ↔ Entitled x k b z := by
  constructor
  · rintro rfl
    exact ⟨split x k b,threshold x k b⟩
  · rintro ⟨sum,law⟩
    have eq (n) (p : 0 < n) := (law n p).trans (threshold x k b n p).symm
    have a := eq (z.claim + 1) (by omega)
    have c := eq (amount x k b + 1) (by omega)
    cases z
    simp only [balance,Balance.mk.injEq] at *
    omega

theorem result_iff (x : File) (k : Expense) (b : Bool) (z : Balance) :
    view x k = (some b,some z) ↔
      single x = true ∧ verdict (desk x) = some b ∧ actual x = true ∧
      (x.complete = .yes ∧ ∀ a ∈ x.grants, a.effective = .yes ∨ a.effective = .no) ∧
      Entitled x k b z := by
  rw [← Inside.Copy.complete,← exactBalance]
  cases s : single x <;> cases v : verdict (desk x) <;>
    simp [view,settle,judge,s,v]
  rename_i t
  by_cases u : t = b
  · subst b
    simp [and_assoc]
  · simp [u]

theorem held_iff (x : File) (k : Expense) (b : Bool) (z : Balance)
    (h : view x k = (some b,some z)) (n : Nat) (p : 0 < n) (u : n ≤ units x) :
    n ≤ z.retained ↔ ¬ Basis x k b (units x - n + 1) := by
  obtain ⟨sum,law⟩ := ((result_iff ..).mp h).2.2.2.2
  have e := law (units x - n + 1) (by omega)
  rw [and_iff_right (show units x - n + 1 ≤ units x by omega)] at e
  rw [← e]
  omega

theorem unverified (x : File) (k : Expense) :
    settle x k = none ↔ actual x = false ∨ resolved x = false ∨ judge x = none := by
  cases a : actual x <;> cases r : resolved x <;> cases v : judge x <;>
    simp [settle,a,r,v]



theorem legacy (x : File) (b : Bool) (m : Nat)
    (h : Inside.Copy.report x .internal = some (b,b,m)) (v : judge x = some b) :
    settle x .principal = some ⟨m,units x - m⟩ := by
  cases b with
  | false =>
    obtain ⟨a,r,_,_,rfl⟩ := (Inside.Copy.defect ..).mp h
    simp [settle,a,r,v,balance,amount,exceptional]
  | true =>
    obtain ⟨a,r,_,_,c⟩ := (Inside.Copy.ordinary ..).mp h
    rcases c with ⟨t,rfl⟩ | ⟨t,rfl⟩ <;> cases q : x.issuance.term <;>
      simp [settle,a,r,v,balance,amount,credit,units,q] at * <;> contradiction

theorem sameMoney (x : File) (k : Expense) (ys zs)
    (y : Closed (leaves x) ys) (z : Closed (leaves x) zs)
    (j : judge (put x ys) = judge (put x zs)) :
    view (put x ys) k = view (put x zs) k := by
  simp only [view,settle,j,sameAct x ys zs y z]
  rfl

end Dogma.Guarantee.PacketVerdict
