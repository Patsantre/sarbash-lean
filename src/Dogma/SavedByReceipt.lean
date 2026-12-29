import Dogma.LeasePerilCompare
import Dogma.OfferOutcome




set_option autoImplicit false

namespace Dogma.Foreign.SavedByReceipt
open Actor LeasePeril

structure View where
  start : Cut
  stop : EndPoint
  text : Reading
  deriving Repr, DecidableEq

def proposal (x : Input) (v : View) := single x v.start v.stop




def standing (v : Reading) (t : Tender) : Bool :=
  t.frame.principal.debtor != t.frame.principal.creditor && t.frame.intact &&
    usable {t with selectPerson := []} && !(grounds v t).isEmpty

def CanOffer (x : Input) (v : View) : Prop :=
  x.r.principal.debtor ≠ x.r.principal.creditor ∧ x.r.intact = true ∧
  Proper {x.tender with selectPerson := []} ∧ ∃ g, LeasePeril.Ground x v.start v.stop v.text g

theorem standing_iff (x v) :
    standing v.text (proposal x v) = true ↔ CanOffer x v := by
  have basis : (grounds v.text (proposal x v)).isEmpty = false ↔
      ∃ g, LeasePeril.Ground x v.start v.stop v.text g := by
    simp only [← reason_iff,proposal]
    cases grounds v.text (single x v.start v.stop) <;> simp [List.isEmpty,exists_or]
  simp only [standing,Bool.and_eq_true,bne_iff_ne,usable_iff,Bool.not_eq_true',basis,and_assoc]
  rfl



theorem duty_boundary (x : Input) (v : View)
    (d : x.r.principal.debtor ≠ x.r.principal.creditor) (i : x.r.intact = true) :
    must v.text (proposal x v) = true ↔
      CanOffer x v ∧ x.tender.selectPerson = [] := by
  rw [proposal,duty_iff]
  constructor
  · rintro ⟨⟨o,s,a,p,f⟩,g⟩
    exact ⟨⟨d,i,⟨o,s,a,rfl,f⟩,g⟩,p⟩
  · rintro ⟨⟨_,_,⟨o,s,a,_,f⟩,g⟩,p⟩
    exact ⟨⟨o,s,a,p,f⟩,g⟩



def allowed (v : Reading) (t : Tender) (c : PersonalOffer.Choice) : Bool :=
  decide (c ∈ PersonalOffer.options v t)

def valid (v : Reading) (t : Tender) (received : Bool) : Bool :=
  taken t received && allowed v t .accept

theorem accept_iff (v t) :
    allowed v t .accept = true ↔ PersonalOffer.Established v t := by
  rw [allowed, decide_eq_true_eq, PersonalOffer.accept]

theorem decline_iff (v t) :
    allowed v t .decline = true ↔
    PersonalOffer.Established v t ∧ ∃ src, src ∈ t.selectPerson := by
  rw [allowed, decide_eq_true_eq, PersonalOffer.decline]

theorem refusal_boundary (v t) (h : PersonalOffer.Established v t) :
    (must v t = true ↔ t.selectPerson = []) ∧
    (allowed v t .decline = true ↔ t.selectPerson ≠ []) ∧
    allowed v t .accept = true := by
  refine ⟨PersonalOffer.only v t h, ?_, (accept_iff ..).mpr h⟩
  rw [decline_iff, and_iff_right h]
  cases t.selectPerson <;> simp [exists_or]

theorem valid_iff (v t b) :
    valid v t b = true ↔ PersonalOffer.Established v t ∧ b = true := by
  rw [valid, Bool.and_eq_true, receipt_iff, accept_iff]
  exact ⟨fun h => ⟨h.2,h.1.2.2⟩,fun ⟨e,a⟩ => ⟨⟨e.2.2.1,e.2.2.2.1,a⟩,e⟩⟩



def rescue (x : Input) (v : View) (b k : Bool) : Bool :=
  risk x v.start v.stop && !x.r.assigned && inFull x.tender &&
    valid v.text (proposal x v) b && k




def Conditions (x : Input) (v : View) : Prop :=
  Exposed x v.start v.stop ∧ x.r.principal.debtor ≠ x.r.principal.creditor ∧
  x.r.intact = true ∧ ¬ Commissioned x.r ∧ Outsider x.r ∧ Same x.r ∧
  x.tender.elsewhereDefective = false ∧
  x.r.proposal.what.units = x.r.principal.units

def Paid (x : Input) (v : View) (b k : Bool) : Prop :=
  Conditions x v ∧ b = true ∧ k = true

theorem rescue_iff (x v b k) : rescue x v b k = true ↔ Paid x v b k := by
  have no : (!x.r.assigned) = true ↔ ¬ Commissioned x.r := by simp [← assigned_iff]
  simp only [rescue, Bool.and_eq_true, risk_iff, no, inFull, beq_iff_eq, valid_iff]
  constructor
  · rintro ⟨⟨⟨⟨e,n⟩,f⟩,⟨⟨d,i,o,s,a,_⟩,y⟩⟩,c⟩
    exact ⟨⟨e,d,i,n,o,s,a,f⟩,y,c⟩
  · rintro ⟨⟨e,d,i,n,o,s,a,f⟩,y,c⟩
    have loss := (loss_iff x v.start v.stop v.text).mpr ⟨n,e⟩
    exact ⟨⟨⟨⟨e,n⟩,f⟩,⟨⟨d,i,o,s,a,Or.inl f,
      Or.inl ⟨.loss,(grounds_iff ..).mp loss⟩⟩,y⟩⟩,c⟩

theorem prior_iff (x : Input) (v : View) (b k : Bool) :
    (evaluate x v.start v.stop v.text b k).saved = true ↔
    Paid x v b k ∧ x.tender.selectPerson = [] := by
  change averted x v.start v.stop b k = true ↔ _
  rw [averted_iff]
  constructor
  · rintro ⟨e,d,i,n,⟨o,s,a,p,_⟩,y,f,c⟩
    exact ⟨⟨⟨e,d,i,n,o,s,a,f⟩,y,c⟩,p⟩
  · rintro ⟨⟨⟨e,d,i,n,o,s,a,f⟩,y,c⟩,p⟩
    exact ⟨e,d,i,n,⟨o,s,a,p,Or.inl f⟩,y,f,c⟩

theorem gap_iff (x : Input) (v : View) (b k : Bool) :
    rescue x v b k ≠ (evaluate x v.start v.stop v.text b k).saved ↔
    Paid x v b k ∧ x.tender.selectPerson ≠ [] := by
  rw [Ne, Bool.eq_iff_iff, rescue_iff, prior_iff]
  constructor
  · intro h
    by_cases p : Paid x v b k
    · exact ⟨p,fun e => h ⟨fun z => ⟨z,e⟩,And.left⟩⟩
    · exact (h ⟨fun z => (p z).elim,And.left⟩).elim
  · exact fun ⟨p,n⟩ h => n (h.mp p).2

theorem consequences (x v b k) (h : rescue x v b k = true) :
    interest x v.start v.stop = some (x.r.proposal.what.giver,x.pledged) ∧
    Reason.loss ∈ grounds v.text (proposal x v) ∧
    standing v.text (proposal x v) = true ∧
    (must v.text (proposal x v) = true ↔ x.tender.selectPerson = []) ∧
    (allowed v.text (proposal x v) .decline = true ↔ x.tender.selectPerson ≠ []) ∧
    (residual x.tender b).openAmount = 0 := by
  obtain ⟨⟨e,d,i,n,o,s,a,f⟩,y,_⟩ := (rescue_iff ..).mp h
  have ev := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1
  have choices := refusal_boundary _ _ ((valid_iff ..).mp ev.2).1
  have rec : taken x.tender b = true := (receipt_iff ..).mpr ⟨o,s,y⟩
  refine ⟨(interest_iff ..).mpr ⟨e,⟨o,d⟩,rfl,rfl⟩,(loss_iff ..).mpr ⟨n,e⟩,
    (standing_iff ..).mpr ⟨d,i,⟨o,s,a,rfl,Or.inl f⟩,.loss,n,e⟩,
    choices.1,choices.2.1,?_⟩
  change x.tender.frame.proposal.what.units = x.tender.frame.principal.units at f
  simp [residual,rec,settle,f]




structure Report where
  original : Answer
  canOffer : Bool
  canAccept : Bool
  canDecline : Bool
  received : Bool
  effective : Bool
  account : Account
  saved : Bool
  deriving Repr, DecidableEq

def assess (x : Input) (v : View) (b k : Bool) : Report :=
  let t := proposal x v
  ⟨evaluate x v.start v.stop v.text b k, standing v.text t,
   allowed v.text t .accept, allowed v.text t .decline, taken t b,
   valid v.text t b, residual t b, rescue x v b k⟩

def Meaning (x : Input) (v : View) (b k : Bool) (z : Report) : Prop :=
  Permitted x v.start v.stop v.text b k z.original ∧
  (z.canOffer = true ↔ CanOffer x v) ∧
  (z.canAccept = true ↔ PersonalOffer.Established v.text (proposal x v)) ∧
  (z.canDecline = true ↔ PersonalOffer.Established v.text (proposal x v) ∧
    ∃ src, src ∈ x.tender.selectPerson) ∧
  (z.received = true ↔ Outsider x.r ∧ Same x.r ∧ b = true) ∧
  (z.effective = true ↔ PersonalOffer.Established v.text (proposal x v) ∧ b = true) ∧
  Balances x.r.principal.units (if z.received then x.r.proposal.what.units else 0) z.account ∧
  (z.saved = true ↔ Paid x v b k)

theorem assess_iff (x v b k z) : assess x v b k = z ↔ Meaning x v b k z := by
  constructor
  · rintro rfl
    exact ⟨(evaluate_iff ..).mp rfl,standing_iff ..,accept_iff ..,decline_iff ..,
      receipt_iff ..,valid_iff ..,(settle_iff ..).mp rfl,rescue_iff ..⟩
  · rintro ⟨old,o,a,d,r,e,f,s⟩
    have rec : taken (proposal x v) b = z.received :=
      Bool.eq_iff_iff.mpr ((receipt_iff ..).trans r.symm)
    have bal : residual (proposal x v) b = z.account := by
      rw [residual,rec]
      exact (settle_iff ..).mpr f
    simp only [assess]
    rw [(evaluate_iff ..).mpr old, Bool.eq_iff_iff.mpr ((standing_iff ..).trans o.symm),
      Bool.eq_iff_iff.mpr ((accept_iff ..).trans a.symm),
      Bool.eq_iff_iff.mpr ((decline_iff ..).trans d.symm),rec,
      Bool.eq_iff_iff.mpr ((valid_iff ..).trans e.symm),bal,
      Bool.eq_iff_iff.mpr ((rescue_iff ..).trans s.symm)]

end Dogma.Foreign.SavedByReceipt
