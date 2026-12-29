import Dogma.RemedyClassShare




set_option autoImplicit false
namespace Dogma.Guarantee.Main.Scope.OnReceipt
open Initiative.Limit
variable {K : Type}

def period (x : Matter K) :=
  x.sent.text.object==Obligations.IndependentGuarantee.Subject.money x.currency &&
  x.sent.text.quantity==Obligations.IndependentGuarantee.Quantity.fixed x.face &&
  active x.sent x.marks x.face x.claim.time && active x.sent x.marks x.face x.payment.time &&
  decide (x.payment.what.units ≤ x.face)

def linked (x : Matter K) :=
  let g := x.sent.text
  issue .applicant g x.debt x.request && x.breach==.unjustifiedCall &&
    x.claim.deal==g.id && called g x.claim.what && g.issued.through x.claim.time &&
    x.claim.time.earlier x.payment.time && x.claim.uid != x.payment.uid && x.claim.uid != x.back.uid &&
    Ledger.applyTo g x.claim.uid x.cut x.payment &&
    decide (x.payment.what.units ≤ x.claim.what.amount) && reimbursed (project x .works) && period x

def Ties (x : Matter K) :=
  let g := x.sent.text
  issue .applicant g x.debt x.request=true ∧ x.breach=.unjustifiedCall ∧
    x.claim.deal=g.id ∧ called g x.claim.what=true ∧ g.issued.through x.claim.time=true ∧
    x.claim.time.earlier x.payment.time=true ∧ x.claim.uid≠x.payment.uid ∧ x.claim.uid≠x.back.uid ∧
    Ledger.applyTo g x.claim.uid x.cut x.payment=true ∧ x.payment.what.units≤x.claim.what.amount ∧
    reimbursed (project x .works)=true ∧
    g.object=.money x.currency ∧ g.quantity=.fixed x.face ∧
    active x.sent x.marks x.face x.claim.time=true ∧ active x.sent x.marks x.face x.payment.time=true ∧
    x.payment.what.units≤x.face

theorem linked_iff (x : Matter K) : linked x=true ↔ Ties x := by
  simp [linked,Ties,period,and_assoc]

def route (x : Matter K) := if linked x then some (address x) else none

theorem route_iff (x : Matter K) (r) : route x=some r ↔ Ties x ∧ r=address x := by
  cases h : linked x <;> simp [route,h,← linked_iff] <;> exact eq_comm

theorem parties {x : Matter K} {r} (h : route x=some r) :
    r.kind=x.kind ∧ r.forWhom=x.back.what.fromParty ∧ r.against=x.payment.what.beneficiary ∧
    r.refund=x.back.uid ∧ r.debt=x.debt.key ∧ r.value=x.back.what.amount ∧
    x.back.what.payment=x.payment.uid ∧ x.payment.what.call=x.claim.uid ∧
    0<r.value ∧ r.value≤x.payment.what.units ∧ x.payment.what.units≤x.claim.what.amount ∧
    x.payment.what.units≤x.face ∧ x.back.time.through x.cut=true := by
  obtain ⟨⟨j,_,_,_,_,_,_,_,p,l,m,_,_,_,_,b⟩,rfl⟩ := (route_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,d,c,_⟩ := (links ..).mp j
  obtain ⟨_,_,e,_,_,_,_,k,_⟩ := (Ledger.post_iff ..).mp p
  obtain ⟨_,_,u,w,_,_,_,_,t,q,g⟩ := (reimbursed_iff ..).mp m
  exact ⟨rfl,(w.trans d.symm).symm,(e.trans c.symm).symm,rfl,rfl,rfl,u,k,q,g,l,b,t⟩

def relevant [DecidableEq K] (x : Matter K) (p : Provision K) :=
  decide (p.kind = x.kind) && p.breach==x.breach

def remedies [DecidableEq K] (x : Matter K) (laws : Option (List (Provision K))) :=
  if linked x then laws.map (List.filter (relevant x)) else none

theorem available [DecidableEq K] (x : Matter K) (laws p) :
    (∃ rs, remedies x laws=some rs ∧ p ∈ rs) ↔
      Ties x ∧ (∃ rs, laws=some rs ∧ p ∈ rs) ∧ p.kind=x.kind ∧ p.breach=x.breach := by
  cases h : linked x <;> cases laws <;>
    simp [remedies,←linked_iff,h,List.mem_filter,relevant,and_assoc]

def filed (x : Matter K) (m : Item Motion) :=
  x.back.time.earlier m.time && m.time.through x.cut && m.deal==x.debt.deal &&
  m.what.contract==m.deal && m.what.debt==x.debt.key && m.what.claimant==x.debt.debtor &&
  m.what.respondent==x.debt.creditor && m.what.forRefund==x.back.uid &&
  EventKeys.distinct [x.claim.uid,x.payment.uid,x.back.uid,m.uid]

theorem earlier (x : Matter K) (m r) :
    refer x m=some r ↔ route x=some r ∧ x.debt.basis=.agreement ∧
    x.payment.what.units=x.claim.what.amount ∧ filed x m=true := by
  have k : (∀ s, qualified x m s=true) ↔ qualified x m .works=true :=
    ⟨fun f => f .works,fun e s => (ignore x m s .works).trans e⟩
  rw [routed,k,route_iff]
  simp only [qualified,Initiative.Limit.covered,Initiative.start_iff,belongs_iff,
    Ties,project,filed,Bool.and_eq_true,beq_iff_eq,EventKeys.distinct_iff]
  constructor
  · rintro ⟨⟨⟨⟨a,b,c,d,e,f,g,h,i,j,k⟩,l,n,o,p,q,s,t,u,v,w⟩,_,y,z,x1,x2,x3⟩,rfl⟩
    exact ⟨⟨⟨a,c,d,e,f,g,h,i,j,Nat.le_of_eq k,l,y,z,x1,x2,x3⟩,rfl⟩,b,k,
      ⟨⟨⟨⟨⟨⟨⟨⟨n,o⟩,p⟩,q⟩,s⟩,t⟩,u⟩,v⟩,w⟩⟩
  · rintro ⟨⟨⟨a,c,d,e,f,g,h,i,j,_,l,y,z,x1,x2,x3⟩,rfl⟩,b,k,
      ⟨⟨⟨⟨⟨⟨⟨⟨n,o⟩,p⟩,q⟩,s⟩,t⟩,u⟩,v⟩,w⟩⟩
    exact ⟨⟨⟨⟨a,b,c,d,e,f,g,h,i,j,k⟩,l,n,o,p,q,s,t,u,v,w⟩,True.intro,y,z,x1,x2,x3⟩,rfl⟩

theorem oldLaw [DecidableEq K] (x : Matter K) (m laws p) :
    (∃ rs, consult x m laws=some rs ∧ p ∈ rs) ↔
    (∃ rs, remedies x laws=some rs ∧ p ∈ rs) ∧ x.debt.basis=.agreement ∧
    x.payment.what.units=x.claim.what.amount ∧ filed x m=true ∧ p.relief=m.what.relief := by
  rw [source,earlier,route_iff,available]
  simp only [and_true,true_and,and_assoc,and_left_comm,and_comm]
end Dogma.Guarantee.Main.Scope.OnReceipt
