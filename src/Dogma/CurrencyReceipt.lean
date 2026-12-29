import Dogma.CurrencyCases





set_option autoImplicit false
namespace Dogma.Currency.Receipt

inductive Force where | suggested | required
  deriving DecidableEq, Repr

structure Posted where
  transfer : Item Delivery
  used : PaymentKind
  deriving DecidableEq, Repr


structure Scope where
  forPayment : Item Delivery
  finding : Permit
  deriving DecidableEq, Repr

def request (c : Case) (x : Nat) (kind : PaymentKind) (p : Scope) : Case :=
  {c with clause:=.effective x kind,permit:=p.finding}

def checkAt (v : Force) (c : Case) (p : Scope) (g : Posted) (x : Nat) (proposed : PaymentKind) :=
  c.clause == .effective x proposed && c.debtor != c.creditor &&
  p.forPayment == g.transfer && (v == .suggested || proposed == g.used) &&
  permission p.finding x c.ticket g.used == .yes &&
  g.transfer.time == c.time && g.transfer.uid == c.ticket &&
  (owed (request c x g.used p) c.n).direct g.transfer && decide (0 < c.n)

def Accepted (v : Force) (c : Case) (p : Scope) (g : Posted)
    (x : Nat) (proposed : PaymentKind) :=
  c.clause = .effective x proposed ∧ c.debtor ≠ c.creditor ∧
  p.forPayment = g.transfer ∧ (v = .suggested ∨ proposed = g.used) ∧
  Permitted p.finding x c.ticket g.used ∧
  g.transfer.time = c.time ∧ g.transfer.uid = c.ticket ∧
  Qualifies (owed (request c x g.used p) c.n) g.transfer ∧ 0 < c.n

theorem check_iff (v c p g x f) :
    checkAt v c p g x f = true ↔ Accepted v c p g x f := by
  simp [checkAt,Accepted,permitted_iff,direct_iff,and_assoc]

def verify (v : Force) (c : Case) (p : Scope) (received : Option Posted) : Option Account :=
  match c.clause,received with
  | .effective x f,some g =>
    if checkAt v c p g x f then some (settle c.n g.transfer.what.units) else none
  | _,_ => none

theorem verify_iff (v c p r a) :
    verify v c p r = some a ↔
    ∃ g x f, r = some g ∧ Accepted v c p g x f ∧ Balances c.n g.transfer.what.units a := by
  cases r <;> cases h : c.clause <;>
    simp [verify,h,Accepted,←settle_iff,check_iff,and_assoc]

theorem old_answer (v c p g x f) (h : Accepted v c p g x f) (i t) :
    settlement i t (request c x g.used p) g.transfer =
      some (settle c.n g.transfer.what.units) := by
  obtain ⟨_,_,_,_,ok,time,key,belongs,positive⟩ := h
  have e : calculate .inRussia i t (request c x g.used p) = .effective x g.used c.n :=
    (effective_iff ..).mpr ⟨rfl,positive,rfl,Or.inr ok⟩
  apply (event_iff ..).mpr
  exact ⟨_,by rw [e]; rfl,time,key,belongs,(settle_iff ..).mp rfl⟩

end Dogma.Currency.Receipt
