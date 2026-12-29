import Dogma.ElectionSimultaneous

set_option autoImplicit false
namespace Dogma.MixedElection.History.Simultaneous
open Alternative
variable (h : History)

theorem actor_iff (x p) (r : Ready h) :
    h.actor x = p ↔ Authority h.v (h.side x) x.time p := by
  apply power_iff
  unfold side
  split
  · exact r.1.1
  · exact r.1.2.1

theorem open_iff (p : Power) :
    review h = some (.openChoice p) ↔
      Ready h ∧ h.Vacant ∧ Authority h.v h.now h.t p := by
  rw [review_iff]
  refine and_congr_right fun r => ?_
  rw [← power_iff _ _ _ _ r.1.2.1,← vacant_iff,finding]
  cases h.pick with
  | none => simp
  | some x => simp only; cases h.xs.any (satisfies h.old x h.m.date) <;> simp

theorem satisfied_iff (x p) :
    review h = some (.satisfiedBefore x p) ↔
      Ready h ∧ h.Prior x ∧ h.PaidBefore x ∧ Authority h.v (h.side x) x.time p := by
  rw [review_iff]
  refine and_congr_right fun r => ?_
  have k : h.Prior x ∧ h.PaidBefore x ↔ h.Chosen x ∧ h.PaidBefore x := by
    refine ⟨fun ⟨u,w⟩ => ⟨Or.inl u,w⟩,?_⟩
    rintro ⟨a | ⟨_,a⟩,b⟩
    · exact ⟨a,b⟩
    · exact False.elim (h.noEarlier x a.1 b)
  rw [← actor_iff _ _ _ r,← and_assoc,k,← picked_iff _ _ (ordered h r),← before_iff,finding]
  cases h.pick with
  | none => simp
  | some y =>
    by_cases e : y = x
    · subst y; simp only; cases h.xs.any (satisfies h.old x h.m.date) <;> simp
    · simp only; cases h.xs.any (satisfies h.old y h.m.date) <;> simp [e]



theorem bound_iff (x p s b) :
    review h = some (.bound x p s b) ↔
      Ready h ∧ h.Chosen x ∧ ¬h.PaidBefore x ∧ Authority h.v (h.side x) x.time p ∧
        h.Begins x s ∧ h.Balance x b := by
  rw [review_iff]
  refine and_congr_right fun r => ?_
  by_cases c : h.Chosen x
  · rw [← actor_iff _ _ _ r,← begins_iff _ _ _ c,← balance_iff,← before_iff,
      finding,(h.picked_iff x (ordered h r)).mpr c]
    simp only; cases h.xs.any (satisfies h.old x h.m.date) <;> simp [c]
  · have no := mt (h.picked_iff x (ordered h r)).mp c
    rw [finding]
    cases q : h.pick with
    | none => simp [c]
    | some y =>
      have ne : y ≠ x := fun e => no (by rw [q,e])
      simp only; cases h.xs.any (satisfies h.old y h.m.date) <;> simp [c,ne]

theorem claim_iff (x p s b) :
    review h = some (.bound x p s (some b)) ↔
    Ready h ∧ h.Chosen x ∧ ¬h.PaidBefore x ∧ Authority h.v (h.side x) x.time p ∧
      h.Begins x s ∧ ¬h.PaidAfter x ∧ b = owes h.now x.what.act := by
  simp [bound_iff,Balance]

theorem discharged_iff (x p s) :
    review h = some (.bound x p s none) ↔
    Ready h ∧ h.Chosen x ∧ ¬h.PaidBefore x ∧ Authority h.v (h.side x) x.time p ∧
      h.Begins x s ∧ h.PaidAfter x := by
  simp [bound_iff,Balance]

theorem stays (x p s b) (out : review h = some (.bound x p s (some b))) :
    p.person = x.what.actor ∧ x.what.act ∈ h.old.acts ∧
      Cession.Content (owes h.old x.what.act) b ∧ b.debtor = h.old.d ∧
      b.creditor = h.m.next ∧ b.units = x.what.act.units ∧
      b.object = x.what.act.object ∧ b.key = h.m.key ∧ b.deal = h.m.deal := by
  obtain ⟨r,c,_,a,_,_,rfl⟩ := (claim_iff h ..).mp out
  have u := h.actual x c
  have t := r.1.2.2.2.2.2.1
  rw [← (actor_iff h x p r).mpr a]
  exact ⟨u.1,u.2.1,((Cession.replace_iff (owes h.old x.what.act) _ .creditor h.m.next).mp rfl).1,
    rfl,rfl,rfl,rfl,t.2.1,t.1⟩

def may (p : Power) (a : Act) :=
  review h == some (.openChoice p) && choice h.now 1 [a]

theorem may_iff (p a) :
    may h p a = true ↔ Ready h ∧ h.Vacant ∧ Authority h.v h.now h.t p ∧ a ∈ h.old.acts := by
  simp only [may,Bool.and_eq_true,beq_iff_eq,open_iff,one]
  exact ⟨fun ⟨⟨g,c,u⟩,_,i⟩ => ⟨g,c,u,i⟩,fun ⟨g,c,u,i⟩ => ⟨⟨g,c,u⟩,g.1.2.1,i⟩⟩

theorem retained (g : Ready h) (defaultCase : h.old.grantTo = none)
    (timely : h.t.through h.old.deadline = true) (a : Act) :
    may h ⟨h.old.d,.defaultDebtor⟩ a = true ↔ h.Vacant ∧ a ∈ h.old.acts := by
  rw [may_iff]
  exact ⟨fun u => ⟨u.2.1,u.2.2.2⟩,fun ⟨u,i⟩ => ⟨g,u,⟨Or.inl defaultCase,timely,rfl⟩,i⟩⟩

theorem delay (g : Ready h) (defaultCase : h.old.grantTo = none)
    (late : h.old.deadline.earlier h.t = true) (a : Act) :
    may h ⟨h.m.next,.debtorLate⟩ a = true ↔ h.Vacant ∧ a ∈ h.old.acts := by
  rw [may_iff]
  exact ⟨fun u => ⟨u.2.1,u.2.2.2⟩,fun ⟨u,i⟩ => ⟨g,u,⟨Or.inl defaultCase,late,rfl⟩,i⟩⟩

theorem returned (g : Ready h) (w : Grant) (given : ByGrant h.v h.old w)
    (late : h.old.deadline.earlier h.t = true) (a : Act) :
    may h ⟨h.old.d,.returned w⟩ a = true ↔ h.Vacant ∧ a ∈ h.old.acts := by
  rw [may_iff]
  exact ⟨fun u => ⟨u.2.1,u.2.2.2⟩,fun ⟨u,i⟩ => ⟨g,u,⟨given,late,rfl⟩,i⟩⟩


end Dogma.MixedElection.History.Simultaneous
