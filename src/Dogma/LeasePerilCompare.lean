import Dogma.LeasePerilTender

set_option autoImplicit false
namespace Dogma.Foreign.LeasePeril
open Actor

structure Answer where
  exposed : Bool
  holder : Option (Person × Key)
  loss : Bool
  duty : Bool
  saved : Bool
  deriving Repr, DecidableEq



def evaluate (x : Input) (c : Cut) (s : EndPoint) (v : Reading)
    (received causal : Bool) : Answer :=
  let t := single x c s
  ⟨risk x c s, interest x c s, decide (Reason.loss ∈ grounds v t),
   must v t, averted x c s received causal⟩

def Permitted (x : Input) (c : Cut) (s : EndPoint) (v : Reading)
    (received causal : Bool) (a : Answer) : Prop :=
  (a.exposed = true ↔ Exposed x c s) ∧
  (∀ who asset, a.holder = some (who,asset) ↔
    Exposed x c s ∧ Third x ∧ who = x.r.proposal.what.giver ∧ asset = x.pledged) ∧
  (a.loss = true ↔ ¬ Commissioned x.r ∧ Exposed x c s) ∧
  (a.duty = true ↔ Proper x.tender ∧ ∃ g, Ground x c s v g) ∧
  (a.saved = true ↔ Exposed x c s ∧ Settlement x received causal)

theorem evaluate_iff (x : Input) (c : Cut) (s : EndPoint) (v : Reading)
    (received causal : Bool) (a : Answer) :
    evaluate x c s v received causal = a ↔ Permitted x c s v received causal a := by
  have loss : decide (Reason.loss ∈ grounds v (single x c s)) = true ↔
      ¬ Commissioned x.r ∧ Exposed x c s := by rw [decide_eq_true_eq, loss_iff]
  constructor
  · rintro rfl
    exact ⟨risk_iff .., interest_iff x c s, loss, duty_iff .., averted_iff ..⟩
  · obtain ⟨e,i,g,d,f⟩ := a
    rintro ⟨he,hi,hg,hd,hf⟩
    have eq : interest x c s = i := by
      have all (w k) : interest x c s = some (w,k) ↔ i = some (w,k) :=
        (interest_iff ..).trans (hi w k).symm
      cases h : i with
      | some p => exact (all p.1 p.2).mpr h
      | none =>
        cases q : interest x c s with
        | none => rfl
        | some p => have bad := (all p.1 p.2).mp q; rw [h] at bad; contradiction
    simp only [evaluate, Answer.mk.injEq]
    exact ⟨Bool.eq_iff_iff.mpr ((risk_iff ..).trans he.symm), eq,
      Bool.eq_iff_iff.mpr (loss.trans hg.symm),
      Bool.eq_iff_iff.mpr ((duty_iff ..).trans hd.symm),
      Bool.eq_iff_iff.mpr ((averted_iff ..).trans hf.symm)⟩



theorem agreement_iff (x : Input) (c d : Cut) (s : EndPoint) (v : Reading)
    (received causal : Bool) :
    evaluate x c s v received causal = evaluate x d s v received causal ↔
    (Exposed x c s ↔ Exposed x d s) := by
  have bit (k : Cut) : risk x k s = (matchesBasis x && live k s x.l x.r) := by
    apply Bool.eq_iff_iff.mpr
    rw [risk_iff, Bool.and_eq_true, matches_iff, live_iff]
    rfl
  rw [← risk_iff, ← risk_iff, ← Bool.eq_iff_iff]
  constructor
  · exact fun h => congrArg Answer.exposed h
  · intro h
    have same : record x c s = record x d s := by
      unfold record
      rw [← bit, ← bit, h]
    unfold evaluate interest averted single
    rw [h,same]

theorem cutDifference (a b : Moment) (p : Bool) :
    (¬ ((p = true ∧ By a b) ↔ p = true)) ↔ p = true ∧ Before b a := by
  cases p <;> simp [By, Before] <;> omega

theorem breachGap (x : Input) (s : EndPoint) (v : Reading) (received causal : Bool) :
    evaluate x .byBreach s v received causal ≠ evaluate x .byRight s v received causal ↔
    Exposed x .byRight s ∧ Before x.l.defaultAt x.l.letAt := by
  have step : Exposed x .byBreach s ↔ Exposed x .byRight s ∧ By x.l.letAt x.l.defaultAt := by
    simp only [Exposed, ← live_iff, oldLive, breach_iff, and_assoc]
  rw [Ne, agreement_iff, step, ← risk_iff, cutDifference]

theorem rightGap (x : Input) (s : EndPoint) (v : Reading) (received causal : Bool) :
    evaluate x .byRight s v received causal ≠ evaluate x .byOffer s v received causal ↔
    Exposed x .byOffer s ∧ Before x.l.rightAt x.l.letAt := by
  have step : Exposed x .byRight s ↔ Exposed x .byOffer s ∧ By x.l.letAt x.l.rightAt := by
    simp only [Exposed, ← live_iff, right_iff, and_assoc]
  rw [Ne, agreement_iff, step, ← risk_iff, cutDifference]

theorem isolated (x : Input) (c : Cut) (s : EndPoint) (q : ¬ Commissioned x.r)
    (p : Proper x.tender) (n : ¬ Arrears x.tender) :
    must .listed (single x c s) = risk x c s := by
  apply Bool.eq_iff_iff.mpr
  rw [listed_iff x c s q, risk_iff]
  simp [p,n]

theorem arrears (x : Input) (c : Cut) (s : EndPoint) (q : ¬ Commissioned x.r)
    (p : Proper x.tender) (a : Arrears x.tender) :
    must .listed (single x c s) = true :=
  (listed_iff x c s q).mpr ⟨p,Or.inl a⟩


def prior (x : Input) (s : EndPoint) : Tender :=
  {x.tender with threats := [leaseRisk x.l x.r s]}

theorem oldTender (x : Input) (s : EndPoint) (h : Fixed x) :
    single x .byBreach s = prior x s := by
  unfold single record
  rw [(matches_iff x).mpr h, Bool.true_and, oldLive]
  rfl

theorem oldRisk (x : Input) (s : EndPoint) :
    risk x .byBreach s = true ↔ Fixed x ∧ LiveRisk x.l x.r s := by
  rw [risk_iff, Exposed, ← live_iff, oldLive, leased_iff]

theorem oldProtection (x : Input) (s : EndPoint) (received causal : Bool) (h : Fixed x) :
    averted x .byBreach s received causal =
    Tenants.protectedLease x.basis (prior x s) s received causal := by
  apply Bool.eq_iff_iff.mpr
  rw [averted_iff, ← risk_iff, oldRisk, Tenants.fixed]
  have k : x.r.assigned = false ↔ ¬ Commissioned x.r := by simp [← assigned_iff]
  simp only [prior, h.2.1, h.2.2, List.mem_cons, true_or, true_and, h, Settlement]
  change (_ ∧ _) ↔ _ ∧ _ ∧ x.r.assigned = false ∧ _
  rw [k]
  constructor
  · rintro ⟨u,d,i,q,p,a,f,b⟩
    exact ⟨d,i,q,p,u,p.1,p.2.1,a,f,b⟩
  · rintro ⟨d,i,q,p,u,_,_,a,f,b⟩
    exact ⟨u,d,i,q,p,a,f,b⟩

end Dogma.Foreign.LeasePeril
