import Dogma.AskRecipientTests


set_option autoImplicit false
namespace Dogma.Verification.Request
open Recipient
inductive Choice where | demand (text : Ask) | omit
  deriving Repr, DecidableEq

def form (b : Bond) (p : Person) : Ask := ⟨b,b.debtor,b.creditor,p,subject b p⟩

def choices (b : Bond) (e : Item Delivery) (l : Limits) : List Choice :=
  if b.debtor != b.creditor && e.what.recipient != b.debtor &&
      ({b with creditor:=e.what.recipient} : Bond).direct e && demandProof l
  then [.demand (form b e.what.recipient),.omit] else []

theorem both (b e l a) : a∈choices b e l ↔
    b.debtor≠b.creditor ∧ e.what.recipient≠b.debtor ∧
    Qualifies {b with creditor:=e.what.recipient} e ∧
    l.agreement=false ∧ l.usage=false ∧ l.nature=false ∧
    (a=Choice.demand (form b e.what.recipient) ∨ a=.omit) := by
  unfold choices
  split <;> rename_i h <;> simp only [Bool.and_eq_true,bne_iff_ne,direct_iff,ask_iff,and_assoc] at h
  · simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  · apply iff_of_false (by simp)
    rintro ⟨u,v,w,x,y,z,_⟩;exact h ⟨u,v,w,x,y,z⟩

theorem atPayment (v l f e ys xs t z)
    (ok : assess v l f e ys xs t=some z) :
    z.entitled=true ↔ .demand (form f.bond e.what.recipient)∈choices f.bond e l ∧
      .omit∈choices f.bond e l := by
  obtain ⟨s,a,d,_⟩ := (recorded ..).mp ok
  simp only [scope,Bool.and_eq_true,bne_iff_ne,and_assoc] at s
  have u : Qualifies {f.bond with creditor:=e.what.recipient} e := d.1
  rw [(effect _ _ _ _ _ _ _ _ ok).1]
  simp [both,s.1,s.2.1,u,and_assoc]

theorem proposal :
    choices debt (paid 99) {}=[.demand Tests.asks.what,.omit] ∧
    choices debt (paid 20) {}=[.demand Tests.own.what,.omit] ∧
    choices debt (paid 10) {}=[] ∧ choices debt (paid 20) {agreement:=true}=[] ∧
    choices debt {paid 99 with deal:=4} {}=[] := by decide
end Dogma.Verification.Request
