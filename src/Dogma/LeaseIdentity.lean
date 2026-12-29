import Dogma.TenantRisk

set_option autoImplicit false
namespace Dogma.Foreign.Tenants
open Actor
structure Basis where
  lease : Lease
  debt : Bond
  offer : Item Delivery
  deriving Repr, DecidableEq

def cited (b : Basis) (t : Tender) (s : EndPoint) :=
  b.debt==t.frame.principal && b.offer==t.frame.proposal &&
    decide (leaseRisk b.lease t.frame s∈t.threats) &&
    t.frame.principal.debtor != t.frame.principal.creditor &&
    t.frame.intact && !t.frame.assigned && usable t

def protectedLease (b : Basis) (t : Tender) (s : EndPoint) (received causal : Bool) :=
  cited b t s && prevented b.lease t s received causal

theorem fixed (b t s received causal) :
    protectedLease b t s received causal=true ↔
    b.debt=t.frame.principal ∧ b.offer=t.frame.proposal ∧
    leaseRisk b.lease t.frame s∈t.threats ∧ t.frame.principal.debtor≠t.frame.principal.creditor ∧
    t.frame.intact=true ∧ t.frame.assigned=false ∧ Proper t ∧
    LiveRisk b.lease t.frame s ∧ Outsider t.frame ∧ Same t.frame ∧ received=true ∧
    t.frame.proposal.what.units=t.frame.principal.units ∧ causal=true := by
  simp [protectedLease,cited,usable_iff,avoids_iff,and_assoc]

theorem support (b t s received causal v)
    (h : protectedLease b t s received causal=true) :
    must v t=true ∧ Reason.loss∈grounds v t := by
  obtain ⟨_,_,m,_,_,q,p,l,_⟩ := (fixed ..).mp h
  exact danger _ _ p (by simp [←assigned_iff,q]) ⟨_,m,(danger_iff ..).mp ((source ..).mpr l)⟩

def payment := securedPayment 7
def reference : Basis := ⟨lease,payment.frame.principal,payment.frame.proposal⟩
def withRisk (t : Tender) :=
  {t with threats:=[leaseRisk lease t.frame .enforced]}
def sameNumbers := {payment with frame:={payment.frame with
  principal:={payment.frame.principal with source:=99}}}
def swapped := {payment with frame:={payment.frame with
  proposal:={payment.frame.proposal with uid:=9}}}
def effect (t) := protectedLease reference t .enforced true true
theorem newRecord :
    effect (withRisk payment)=true ∧ effect payment=false ∧
    prevented lease sameNumbers .enforced true true=true ∧
    effect (withRisk sameNumbers)=false ∧ effect (withRisk swapped)=false ∧
    effect {sameNumbers with threats:=(withRisk payment).threats}=false ∧
    protectedLease reference (withRisk payment) .enforced false true=false ∧
    protectedLease reference (withRisk payment) .enforced true false=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.Tenants
