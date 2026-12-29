import Dogma.BackingForms
set_option autoImplicit false
namespace Dogma.Backing.Return
open Obligations.Security



abbrev History := List (Item Delivery)
structure Lane where
  terms : Bond
  deliveries : History
  deriving Repr, DecidableEq

def issue (b : Bond) := {b with creditor:=b.debtor,debtor:=b.creditor}
def received (a : Lane) (t : Moment) := volume (issue a.terms) t a.deliveries
def paid (a : Lane) (t : Moment) := volume a.terms t a.deliveries

def within (a : Lane) (t : Moment) :=
  decide (paid a t ≤ received a t ∧ received a t ≤ a.terms.units)


def simple : Object → Bool
  | .thing _ | .money _ => true
  | _ => false

def Asset (o : Object) := (∃ k, o=.thing k) ∨ (∃ k, o=.money k)
theorem simple_iff (o) : simple o=true ↔ Asset o := by
  cases o <;> simp [simple,Asset]

def admissible (a : Lane) (t : Moment) :=
  Trace.ordered a.deliveries && a.terms.debtor != a.terms.creditor &&
  a.terms.conduct== .doAct && within a t && a.terms.basis==.agreement && simple a.terms.object &&
  a.deliveries.all (fun e => !e.time.through t || within a e.time)

def Allocated (a : Lane) (t : Moment) :=
  ∃ n k, Received (issue a.terms) t a.deliveries n ∧ Received a.terms t a.deliveries k ∧
    k ≤ n ∧ n ≤ a.terms.units

theorem within_iff (a : Lane) (t : Moment) : within a t=true ↔ Allocated a t := by
  simp only [within,Allocated,received,paid,←received_iff]
  simp

def Good (a : Lane) (t : Moment) :=
  Trace.Admissible a.deliveries ∧ a.terms.debtor ≠ a.terms.creditor ∧
  a.terms.conduct=.doAct ∧ Allocated a t ∧ a.terms.basis=.agreement ∧ Asset a.terms.object ∧
  ∀ e ∈ a.deliveries, e.time.through t=true → Allocated a e.time
theorem good_iff (a : Lane) (t : Moment) : admissible a t=true ↔ Good a t := by
  simp only [admissible,Good,simple_iff,Trace.ordered_iff,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    List.all_eq_true,within_iff,Bool.or_eq_true,Bool.not_eq_true,and_assoc]
  have law (x : Bool) (P : Prop) : ((!x)=true ∨ P) ↔ (x=true → P) := by cases x <;> simp
  simp only [law]

theorem oneSide (a : Lane) (t : Moment) (ok : admissible a t=true)
    (x : Item Delivery) (gave : Qualifies (issue a.terms) x) :
    ¬ Qualifies a.terms x := by
  intro h
  exact ((good_iff ..).mp ok).2.1 (h.2.2.1.1.trans gave.2.2.1.1.symm)

structure Rights where
  contractual : Nat
  restitute : Nat
  deriving DecidableEq, Repr
def paths (binding : Bool) (r : Nat) :=
  if binding then Rights.mk r 0 else ⟨0,r⟩
def result (a : Lane) (t : Moment) (binding : Bool) :=
  if admissible a t then some (paths binding (received a t-paid a t)) else none

theorem result_iff (a : Lane) (t : Moment) (v : Bool) (r : Rights) :
    result a t v=some r ↔ Good a t ∧
      r.contractual+r.restitute+paid a t=received a t ∧
      (v=false → r.contractual=0) ∧ (v=true → r.restitute=0) := by
  rw [←good_iff]
  cases h : admissible a t with
  | false => simp [result,h]
  | true =>
    have k := ((good_iff ..).mp h).2.2.2.1
    rw [←within_iff] at k
    simp only [within,decide_eq_true_eq] at k
    cases v <;> cases r <;> simp [result,h,paths] <;> omega

theorem exclusive (a : Lane) (t : Moment) (v : Bool) (r : Rights) (ok : result a t v=some r) :
    (r.contractual=0 ∨ r.restitute=0) ∧ r.contractual+r.restitute ≤ received a t ∧
    (received a t=0 → r.contractual=0 ∧ r.restitute=0) := by
  obtain ⟨_,h,j,k⟩ := (result_iff ..).mp ok
  cases v <;> simp at * <;> omega

def position (a : Lane) (t : Moment) (valid : Bool) (matured : Nat)
    (returnDue : Moment) : Option Debt := do
  let r ← result a t valid
  let b := a.terms
  if valid then
    return ⟨b.key,b.debtor,b.creditor,.contract,r.contractual,
            min r.contractual (matured-paid a t),Nat.min_le_left ..⟩
  else
    return ⟨b.key,b.debtor,b.creditor,.restitution,r.restitute,
            if returnDue.through t then r.restitute else 0,by split <;> simp⟩

theorem reclaimed (a : Lane) (t : Moment) (m : Nat) (d : Moment) (q : Debt) :
    position a t false m d=some q ↔
    Good a t ∧ q.id=a.terms.key ∧ q.debtor=a.terms.debtor ∧ q.creditor=a.terms.creditor ∧
    q.basis=.restitution ∧ q.balance+paid a t=received a t ∧
    q.due=(if d.through t then q.balance else 0) := by
  cases q with
  | mk k x y b n z le =>
    simp [position,bind,Option.bind_eq_some,result_iff]
    constructor
    · rintro ⟨u,⟨ok,h,k0⟩,⟨rfl,rfl,rfl,rfl,hn,hz⟩⟩
      subst n; simp [k0] at h; exact ⟨ok,rfl,rfl,rfl,rfl,h,hz.symm⟩
    · rintro ⟨ok,rfl,rfl,rfl,rfl,h,hz⟩
      exact ⟨⟨0,n⟩,by simp [ok,h,hz]⟩

theorem independent (a : Lane) (t : Moment) (m n : Nat) (d : Moment) :
    position a t false m d=position a t false n d := rfl

end Dogma.Backing.Return
