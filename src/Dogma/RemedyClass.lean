import Dogma.GuaranteeInitiativeLimit



set_option autoImplicit false
namespace Dogma.Guarantee.Main.Scope
structure Matter (K : Type) where
  kind : K
  sent : Intake.Dispatch
  marks : List Certificate.Attestation
  face : Nat
  currency : Key
  debt : Bond
  breach : Breach
  request : Order
  claim : Item Demand
  payment : Item Ledger.Payment
  back : Item Refund
  cut : Moment
structure Reference (K : Type) where
  kind : K
  breach : Breach
  deal : Deal
  debt : Key
  against : Person
  forWhom : Person
  refund : Key
  value : Nat
  deriving DecidableEq
structure Provision (K : Type) where
  kind : K
  breach : Breach
  relief : Relief
  available : Nat
variable {K : Type}


def project (x : Matter K) (tag : Contract) : Course :=
  ⟨x.sent.text,⟨x.debt,tag,x.breach⟩,x.request,x.claim,x.payment,x.back,x.cut⟩
def qualified (x : Matter K) (m : Item Motion) (tag : Contract) :=
  Initiative.Limit.within (project x tag) m x.sent x.marks x.face x.currency
theorem ignore (x : Matter K) (m a b) : qualified x m a=qualified x m b := rfl
def address (x : Matter K) : Reference K :=
  ⟨x.kind,x.breach,x.debt.deal,x.debt.key,x.debt.creditor,x.debt.debtor,x.back.uid,x.back.what.amount⟩
def refer (x : Matter K) (m : Item Motion) :=
  if qualified x m .works then some (address x) else none
theorem routed (x : Matter K) (m u) :
    refer x m=some u ↔ (∀ tag, qualified x m tag=true) ∧ u=address x := by
  have e : (∀ tag, qualified x m tag=true) ↔ qualified x m .works=true :=
    ⟨fun p => p _,fun p a => (ignore x m a .works).trans p⟩
  rw [e]
  cases h : qualified x m .works <;> simp [refer,h] <;> exact eq_comm
theorem recipients {x : Matter K} {m u} (k : refer x m=some u) :
    u.kind=x.kind ∧ u.forWhom=x.back.what.fromParty ∧
    u.against=x.payment.what.beneficiary ∧ u.refund=x.back.uid ∧ u.debt=x.debt.key ∧
    u.value=x.back.what.amount ∧ x.back.what.payment=x.payment.uid ∧
    x.payment.what.call=x.claim.uid ∧ m.what.claimant=u.forWhom ∧
    m.what.respondent=u.against ∧ x.back.time.earlier m.time=true := by
  obtain ⟨a,rfl⟩ := (routed ..).mp k
  have y := ((Initiative.Limit.covered ..).mp (a .sale)).1
  obtain ⟨b,r,t,_,_,_,_,i,j,_⟩ := (Initiative.start_iff ..).mp y
  obtain ⟨_,p,_,s,_,q,v⟩ := parties _ b r
  exact ⟨rfl,s.symm,p.symm,rfl,rfl,rfl,v,q,i,j,t⟩
def rule (r : Provision K) (tag : Contract) : Rule :=
  ⟨tag,r.breach,r.relief,r.available⟩
def takeFor [DecidableEq K] (x : Matter K) (m : Item Motion) (r : Provision K) :=
  decide (r.kind=x.kind) && r.breach==x.breach && r.relief==m.what.relief
def consult [DecidableEq K] (x : Matter K) (m : Item Motion)
    (table : Option (List (Provision K))) : Option (List (Provision K)) := do
  let _ ← refer x m
  let rules ← table
  some (rules.filter (takeFor x m))
theorem source [DecidableEq K] (x : Matter K) (m table r) :
    (∃ rs, consult x m table=some rs ∧ r ∈ rs) ↔
      refer x m=some (address x) ∧
      (∃ rs, table=some rs ∧ r ∈ rs) ∧ r.kind=x.kind ∧
      r.breach=x.breach ∧ r.relief=m.what.relief := by
  cases g : qualified x m .works <;> cases table <;>
    simp [consult,refer,g,takeFor,List.mem_filter,and_assoc]
end Dogma.Guarantee.Main.Scope
