import Dogma.GuaranteeInspection
import Dogma.CompetingCreditors



set_option autoImplicit false
namespace Dogma.Guarantee.Harm
structure Reasons where
  unreasonable : Bool
  unreliable : Bool
  deriving DecidableEq, Repr
structure Loss where
  paid : Nat
  covered : Nat
  anyway : Nat
  assigned : Nat
  finance : Nat
  connected : Bool
structure Split where
  bank : Nat
  applicant : Nat
  borrowing : Nat
  deriving DecidableEq, Repr

inductive Reading where | net | gross deriving DecidableEq, Repr
def possible (x : Loss) :=
  x.covered≤x.paid ∧ x.anyway≤x.paid ∧ x.assigned≤x.covered ∧
  x.assigned≤x.paid-x.anyway ∧ x.covered-x.assigned≤x.anyway
instance (x : Loss) : Decidable (possible x) := by unfold possible; infer_instance
def payable (v : Reading) (m : Reasons) (x : Loss) : Option Split :=
  if possible x then
    if (m.unreasonable || m.unreliable) && x.connected then
      let actual := x.paid-x.anyway
      some ⟨if v=Reading.net then actual-x.assigned else actual,x.assigned,x.finance⟩
    else some ⟨0,0,0⟩
  else none
theorem award_iff (m x z) (nonzero : z ≠ Split.mk 0 0 0) :
    payable .net m x=some z ↔ possible x ∧
      (m.unreasonable=true ∨ m.unreliable=true) ∧ x.connected=true ∧
      z=⟨x.paid-x.anyway-x.assigned,x.assigned,x.finance⟩ := by
  by_cases h : possible x
  · cases a : m.unreasonable <;> cases b : m.unreliable <;> cases c : x.connected <;>
      simp [payable,a,b,c,h,Ne.symm nonzero] <;> exact eq_comm
  · simp [payable,h]
theorem once (m x z) (e : payable .net m x=some z) :
    z.bank+z.applicant = (if (m.unreasonable || m.unreliable) && x.connected then x.paid-x.anyway else 0) ∧
    z.bank≤x.paid-x.covered ∧ z.applicant≤x.covered := by
  by_cases h : possible x
  · rw [payable,if_pos h] at e
    unfold possible at h
    split at e <;> rename_i k <;> simp [k] at * <;> subst z <;> simp <;> omega
  · simp [payable,h] at e

def wrong : Reasons := ⟨true,false⟩
def falseAct : Reasons := ⟨false,true⟩
def loan (n fee : Nat) : Loss := ⟨100,n,0,n,fee,true⟩
theorem moved :
    payable .net wrong (loan 0 0)=some ⟨100,0,0⟩ ∧
    payable .net wrong (loan 40 3)=some ⟨60,40,3⟩ ∧
    payable .net falseAct (loan 100 3)=some ⟨0,100,3⟩ ∧
    payable .gross wrong (loan 100 3)=some ⟨100,100,3⟩ ∧
    payable .net ⟨true,true⟩ (loan 100 3)=some ⟨0,100,3⟩ ∧
    payable .net wrong (loan 101 0)=none ∧
    payable .net wrong {loan 40 3 with connected:=false}=some ⟨0,0,0⟩ ∧
    payable .net ⟨false,false⟩ (loan 40 3)=some ⟨0,0,0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Harm
