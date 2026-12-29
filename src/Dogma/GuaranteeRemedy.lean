import Dogma.GuaranteeBase



set_option autoImplicit false
namespace Dogma.Guarantee.Main
inductive Relief where | price | damages | restitution deriving DecidableEq, Repr
structure Rule where
  kind : Contract
  breach : Breach
  relief : Relief
  available : Nat
structure Motion where
  contract : Deal
  debt : Key
  claimant : Person
  respondent : Person
  forRefund : Key
  relief : Relief
def applicable (x : Course) (a : Motion) (r : Rule) :=
  r.kind==x.base.kind && r.breach==x.base.breach && r.relief==a.relief &&
  a.contract==x.base.debt.deal && a.debt==x.base.debt.key &&
  a.claimant==x.base.debt.debtor && a.respondent==x.base.debt.creditor &&
  a.forRefund==x.back.uid
theorem rule_iff (x a r) : applicable x a r=true ↔
    r.kind=x.base.kind ∧ r.breach=x.base.breach ∧ r.relief=a.relief ∧
    a.contract=x.base.debt.deal ∧ a.debt=x.base.debt.key ∧
    a.claimant=x.base.debt.debtor ∧ a.respondent=x.base.debt.creditor ∧
    a.forRefund=x.back.uid := by simp [applicable,and_assoc]

structure Funding where
  principal : Person
  refund : Key
  incurred : Nat
  otherwise : Nat
  causal : Bool
def extra (f : Funding) := if f.causal then f.incurred-f.otherwise else 0
theorem increase (f) : 0<extra f ↔ f.causal=true ∧ f.otherwise<f.incurred := by
  cases h : f.causal <;> simp [extra,h] <;> omega

def known (x : Course) (a : Motion) (r : Rule) (f : Funding) :=
  belongs x && reimbursed x && applicable x a r &&
  f.refund==x.back.uid && f.principal==x.g.parties.principal

structure Limits where
  bank : Nat
  fromMain : Nat
  special : Nat
  finance : Nat
  deriving Repr, DecidableEq


def possible (x : Course) (a : Motion) (rule : Option Rule) (cost : Option Funding)
    (allocated : Nat) : Option Limits := do
  let r ← rule
  let f ← cost
  if known x a r f && decide (allocated ≤ r.available ∧ allocated ≤ x.back.what.amount) then
    some ⟨x.payment.what.units - x.back.what.amount, allocated,
      x.back.what.amount-allocated,extra f⟩
  else none

theorem facts (x a r f) : known x a r f=true ↔
    belongs x=true ∧ reimbursed x=true ∧ applicable x a r=true ∧
    f.refund=x.back.uid ∧ f.principal=x.g.parties.principal := by simp [known,and_assoc]

theorem result (x a rule cost u z) : possible x a rule cost u=some z ↔
    ∃ r f, rule=some r ∧ cost=some f ∧ known x a r f=true ∧
    u≤r.available ∧ u≤x.back.what.amount ∧
    z=⟨x.payment.what.units-x.back.what.amount,u,x.back.what.amount-u,extra f⟩ := by
  cases rule <;> cases cost <;> simp [possible,and_assoc]
  intros; exact eq_comm

def shared (x : Course) (f : Funding) : Harm.Loss :=
  ⟨x.payment.what.units,x.back.what.amount,0,x.back.what.amount,extra f,true⟩

theorem once (x a rule cost u z) (h : possible x a rule cost u=some z) :
    z.fromMain+z.special=x.back.what.amount ∧
    z.bank+z.fromMain+z.special=x.payment.what.units ∧
    ∃ f, cost=some f ∧ z.finance=extra f ∧
      Harm.payable .net Harm.wrong (shared x f)=some ⟨z.bank,z.fromMain+z.special,z.finance⟩ := by
  obtain ⟨r,f,_,e,m,_,j,rfl⟩ := (result ..).mp h
  have y := (facts ..).mp m
  have t := (reimbursed_iff _).mp y.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,w⟩ := t
  have b : u+(x.back.what.amount-u)=x.back.what.amount := by omega
  refine ⟨b,?_,f,e,rfl,?_⟩
  · simp; omega
  have p : Harm.possible (shared x f) := by simp [Harm.possible,shared,w]
  rw [Harm.payable, if_pos p]
  simp [Harm.wrong,shared,b]

end Dogma.Guarantee.Main
