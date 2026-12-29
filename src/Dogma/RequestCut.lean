import Dogma.PaymentEffect


set_option autoImplicit false
namespace Dogma.Verification.Request.Cut
open Recipient Redress.WrongPay

def history (s : Story) (t : Moment) := {s with later:=before t s.later}

def application (v l) (s : Story) (xs t) :=
  assess v l s.receiver s.payment s.later xs t

def combined (v l s xs t) :=
  (application v l s xs t).map (fun z => (z,claim v (history s t) t))

theorem checked (v l s xs t z) : combined v l s xs t=some z ↔
    application v l s xs t=some z.1 ∧ z.2=claim v (history s t) t := by
  unfold combined
  cases z
  cases application v l s xs t <;> simp [eq_comm]

theorem agree (v l s xs t z) (ok : combined v l s xs t=some z) :
    s.receiver.bond.debtor≠s.receiver.bond.creditor ∧
    s.payment.what.recipient≠s.receiver.bond.debtor ∧
    ledger v (history s t) t=some z.1.account ∧
    principal v (history s t) t=z.1.claim ∧
    ∀ b, z.2=some b ↔ historical v (history s t) t=some b := by
  obtain ⟨h,k⟩ := (checked ..).mp ok
  unfold application at h
  obtain ⟨u,a,x,y⟩ := (recorded ..).mp h
  simp only [scope,Bool.and_eq_true,bne_iff_ne,and_assoc] at u
  have f : ledger v (history s t) t=some a := (routed_iff ..).mpr x
  refine ⟨u.1,u.2.1,?_,?_,?_⟩
  · rw [←y];exact f
  · rw [principal,f,←y];rfl
  · intro b; rw [k,claim,f];rfl

theorem invalid (v l) (s : Story) (xs t) (h : s.receiver.bond.debtor=s.receiver.bond.creditor) :
    combined v l s xs t=none := by
  simp [combined,application,assess,scope,h]

open Relay
def atDate (s : Story) (t : Moment) :=
  (combined .author {} s [] t).map (fun p =>
    (p.1.account.openAmount,p.1.claim.map Demand.quantity,p.2.map Bond.units))
def later (n d k : Nat) :=
  {confirmed with later:=[sentTo 20 63 2 4,{sentTo 20 37 k d with uid:=n}]}
def coincident :=
  let b := {debt with creditor:=10}
  {confirmed with
    receiver:={confirmed.receiver with bond:=b}
    fault:={confirmed.fault with breach:={confirmed.fault.breach with debt:=b}}}

theorem prefixCases :
    atDate (later 74 8 2) ⟨6,2⟩=some (37,some 37,some 9) ∧
    atDate (later 74 8 2) ⟨8,2⟩=none ∧
    atDate (later 75 8 2) ⟨8,2⟩=some (0,none,some 9) ∧
    atDate (later 75 5 0) ⟨6,2⟩=some (0,none,none) ∧
    atDate (later 75 5 1) ⟨6,2⟩=some (0,none,some 9) ∧
    atDate coincident ⟨5,1⟩=none ∧
    ledger .author (later 74 8 2) ⟨6,2⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Verification.Request.Cut
