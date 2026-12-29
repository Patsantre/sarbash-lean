import Dogma.ReceiverProof
set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Receiver

theorem unique (xs : List Delegate) (h : EventKeys.Unique (xs.map (·.party)))
    (a b : Delegate) (p : a ∈ xs) (q : b ∈ xs) (eq : a.party=b.party) : a=b := by
  induction xs with
  | nil => cases p
  | cons d xs ih =>
    cases h with
    | add apart u =>
      rcases List.mem_cons.mp p with pa|pa <;> rcases List.mem_cons.mp q with pb|pb
      · exact pa.trans pb.symm
      · subst a
        exact False.elim (apart (List.mem_map.mpr ⟨_,pb,eq.symm⟩))
      · subst b
        exact False.elim (apart (List.mem_map.mpr ⟨_,pa,eq⟩))
      · exact ih u pa pb

theorem agent (x c t) (h : Linked x c t) (r) (m : r ∈ x.roster) :
    related x.issue.debt (person x t r)=true := by
  have ok := h.2.2.2.2.2.2.2.2 r m
  simp [appointed,and_assoc] at ok
  simp [related,person,ok.1,ok.2.1,ok.2.2.1]

theorem seen (x t s) : Fault.visible (note x t s) (k x t)=proven s (k x t) := by
  simp [note,Fault.visible,Moment.through_iff]

theorem each (x c t) (h : Linked x c t) (r) (m : r ∈ x.roster) :
    individual x.issue.debt (k x t) r.party (reply x t).agents=proven r.proof (k x t) := by
  have equal (z : Bool) :
      (individual x.issue.debt (k x t) r.party (reply x t).agents).allows z=true ↔
        (proven r.proof (k x t)).allows z=true := by
    rw [individual_iff]
    constructor
    · intro w
      have one := w (person x t r) (List.mem_map.mpr ⟨r,m,rfl⟩) (agent x c t h r m) rfl
      simpa only [person,seen] using one
    · intro w a ma _ e
      obtain ⟨s,ms,rfl⟩ := List.mem_map.mp ma
      have same := unique _ h.2.2.2.2.2.2.2.1 s r ms m e
      subst s
      simpa only [person,seen] using w
  have yes := equal true
  have no := equal false
  cases a : individual x.issue.debt (k x t) r.party (reply x t).agents <;>
    cases b : proven r.proof (k x t) <;> simp [a,b,Evidence.allows] at yes no ⊢

theorem everyoneCleared (x c t) (h : Linked x c t) :
    state x t=.no ↔ proven x.owner (k x t)=.yes ∧
      ∀ r ∈ x.roster, proven r.proof (k x t)=.yes := by
  have w : state x t=.no ↔ exempt .all x.issue.debt t (reply x t)=.yes := by
    cases e : exempt .all x.issue.debt t (reply x t) <;>
      cases f : Fault.locked (reply x t).close t <;> simp [state,liable,e,f]
  rw [w,full]
  change Fault.visible (note x t x.owner) (k x t)=.yes ∧
    (∀ z ∈ (reply x t).agents, related x.issue.debt z=true →
      individual x.issue.debt (k x t) z.who (reply x t).agents=.yes) ↔ _
  rw [seen]
  apply and_congr_right
  intro _
  constructor
  · intro a r m
    rw [← each x c t h r m]
    exact a (person x t r) (List.mem_map.mpr ⟨r,m,rfl⟩) (agent x c t h r m)
  · intro a z m _
    obtain ⟨r,p,rfl⟩ := List.mem_map.mp m
    exact (each _ _ _ h _ p).trans (a _ p)

theorem adverse (x c t l p d b) (ok : decision x c t l=some (p,d,some b)) :
    b.debtor=p ∧ p=x.issue.debt.creditor ∧ b.creditor=x.issue.debt.debtor ∧
    b.units=l.units ∧ b.key≠x.issue.debt.key := by
  obtain ⟨h,rfl,_,_,_,ne,rfl⟩ := (loss ..).mp ok
  rw [h.1]
  exact ⟨rfl,rfl,rfl,rfl,ne⟩

end Dogma.Redress.Cooperate.Receiver
