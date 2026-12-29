import Dogma.LeasePeril



set_option autoImplicit false
namespace Dogma.Foreign.LeasePeril
open Actor




structure Input where
  pledged : Key
  basis : Tenants.Basis
  tender : Tender
  deriving Repr, DecidableEq

abbrev Input.r (x : Input) := x.tender.frame
abbrev Input.l (x : Input) := x.basis.lease

def matchesBasis (x : Input) : Bool :=
  x.pledged == x.l.asset && x.basis.debt == x.r.principal &&
  x.basis.offer == x.r.proposal

def Fixed (x : Input) : Prop :=
  x.pledged = x.l.asset ∧ x.basis.debt = x.r.principal ∧ x.basis.offer = x.r.proposal

def record (x : Input) (c : Cut) (s : EndPoint) : Threat :=
  {leaseRisk x.l x.r s with atRisk := matchesBasis x && live c s x.l x.r}

def single (x : Input) (c : Cut) (s : EndPoint) : Tender :=
  {x.tender with threats := [record x c s]}

def risk (x : Input) (c : Cut) (s : EndPoint) : Bool := imminent x.r (record x c s)

def Exposed (x : Input) (c : Cut) (s : EndPoint) : Prop :=
  Fixed x ∧ Peril c s x.l x.r

theorem matches_iff (x : Input) : matchesBasis x = true ↔ Fixed x := by
  simp [matchesBasis, Fixed, and_assoc]

theorem risk_iff (x : Input) (c : Cut) (s : EndPoint) :
    risk x c s = true ↔ Exposed x c s := by
  rw [risk, danger_iff]
  simp only [Danger, record, leaseRisk, Bool.and_eq_true, matches_iff, live_iff]
  constructor
  · exact fun h => h.2.2.2.2.1
  · intro h
    obtain ⟨a,b,_,d,e,_⟩ := h.2.1
    exact ⟨b,a,d,e.symm,h,True.intro,True.intro,True.intro⟩

theorem identity (x : Input) (c : Cut) (s : EndPoint) (h : risk x c s = true) :
    x.l.asset = x.pledged ∧ x.l.target = x.pledged ∧
    x.l.secured = x.r.principal.key ∧ x.l.securedDeal = x.r.principal.deal ∧
    x.basis.debt = x.r.principal ∧ x.basis.offer = x.r.proposal := by
  obtain ⟨⟨a,b,p⟩,⟨_,_,_,k,t,d,_⟩,_⟩ := (risk_iff ..).mp h
  exact ⟨a.symm,t.trans a.symm,k,d,b,p⟩



def interest (x : Input) (c : Cut) (s : EndPoint) : Option (Person × Key) :=
  if risk x c s && x.r.remote && x.r.principal.debtor != x.r.principal.creditor
  then some (x.l.lessee, x.l.asset) else none

def Third (x : Input) : Prop :=
  Outsider x.r ∧ x.r.principal.debtor ≠ x.r.principal.creditor

theorem interest_iff (x : Input) (c : Cut) (s : EndPoint) (who : Person) (asset : Key) :
    interest x c s = some (who, asset) ↔
    Exposed x c s ∧ Third x ∧ who = x.r.proposal.what.giver ∧ asset = x.pledged := by
  have test : interest x c s = some (who, asset) ↔
      Exposed x c s ∧ Third x ∧ x.l.lessee = who ∧ x.l.asset = asset := by
    simp [interest, risk_iff, Third, remote_iff, and_assoc]
  rw [test]
  constructor
  · rintro ⟨e,q,h,k⟩
    exact ⟨e,q,h.symm.trans e.2.1.2.1,k.symm.trans e.1.1.symm⟩
  · rintro ⟨e,q,h,k⟩
    exact ⟨e,q,e.2.1.2.1.trans h.symm,e.1.1.symm.trans k.symm⟩



def Ground (x : Input) (c : Cut) (s : EndPoint) (v : Reading) : Reason → Prop
  | .loss => ¬ Commissioned x.r ∧ Exposed x c s
  | a => Cause v x.tender a

theorem reason_iff (x : Input) (c : Cut) (s : EndPoint) (v : Reading) (a : Reason) :
    a ∈ grounds v (single x c s) ↔ Ground x c s v a := by
  rw [grounds_iff]
  cases a with
  | loss =>
    have h : Danger x.r (record x c s) ↔ Exposed x c s :=
      (danger_iff ..).symm.trans (risk_iff ..)
    change (¬ Commissioned x.r ∧ ∃ u ∈ [record x c s], Danger x.r u) ↔ _
    simp [Ground, h]
  | _ => rfl

theorem loss_iff (x : Input) (c : Cut) (s : EndPoint) (v : Reading) :
    Reason.loss ∈ grounds v (single x c s) ↔ ¬ Commissioned x.r ∧ Exposed x c s :=
  reason_iff x c s v .loss

theorem duty_iff (x : Input) (c : Cut) (s : EndPoint) (v : Reading) :
    must v (single x c s) = true ↔ Proper x.tender ∧ ∃ a, Ground x c s v a := by
  rw [required_iff]
  simp only [← grounds_iff, reason_iff]
  rfl

theorem listed_iff (x : Input) (c : Cut) (s : EndPoint) (q : ¬ Commissioned x.r) :
    must .listed (single x c s) = true ↔
      Proper x.tender ∧ (Arrears x.tender ∨ Exposed x c s) := by
  rw [duty_iff]
  constructor
  · rintro ⟨p,a,h⟩
    refine ⟨p,?_⟩
    cases a with
    | order => exact False.elim (q h)
    | overdue => exact Or.inl h.2
    | loss => exact Or.inr h.2
    | management => cases h.2.1
  · rintro ⟨p,h|h⟩
    · exact ⟨p,.overdue,q,h⟩
    · exact ⟨p,.loss,q,h⟩



def averted (x : Input) (c : Cut) (s : EndPoint) (received causal : Bool) : Bool :=
  risk x c s && x.r.principal.debtor != x.r.principal.creditor &&
    x.r.intact && !x.r.assigned && usable x.tender &&
    taken x.tender received && inFull x.tender && causal

def Settlement (x : Input) (received causal : Bool) : Prop :=
  x.r.principal.debtor ≠ x.r.principal.creditor ∧ x.r.intact = true ∧
  ¬ Commissioned x.r ∧ Proper x.tender ∧ received = true ∧
  x.r.proposal.what.units = x.r.principal.units ∧ causal = true

theorem averted_iff (x : Input) (c : Cut) (s : EndPoint) (received causal : Bool) :
    averted x c s received causal = true ↔ Exposed x c s ∧ Settlement x received causal := by
  simp only [averted, Bool.and_eq_true, risk_iff, bne_iff_ne,
    usable_iff, receipt_iff, inFull, beq_iff_eq, Settlement, and_assoc]
  have h : (!x.r.assigned) = true ↔ ¬ Commissioned x.r := by simp [← assigned_iff]
  rw [h]
  constructor
  · rintro ⟨e,d,i,q,p,_,_,u,f,k⟩
    exact ⟨e,d,i,q,p,u,f,k⟩
  · rintro ⟨e,d,i,q,p,u,f,k⟩
    exact ⟨e,d,i,q,p,p.1,p.2.1,u,f,k⟩

theorem support (x : Input) (c : Cut) (s : EndPoint) (v : Reading) (received causal : Bool)
    (h : averted x c s received causal = true) :
    interest x c s = some (x.r.proposal.what.giver, x.pledged) ∧
    Reason.loss ∈ grounds v (single x c s) ∧ must v (single x c s) = true := by
  obtain ⟨e,d,_,q,p,_⟩ := (averted_iff ..).mp h
  exact ⟨(interest_iff ..).mpr ⟨e,⟨p.1,d⟩,rfl,rfl⟩,
    (loss_iff ..).mpr ⟨q,e⟩,(duty_iff ..).mpr ⟨p,.loss,q,e⟩⟩

end Dogma.Foreign.LeasePeril
