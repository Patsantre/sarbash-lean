

import BRefusal
import BR2Source

set_option autoImplicit false
namespace Life.Transfer.Bridge

theorem willR2 (w : Will) :
    w.check = (BoundaryC.M2723.positive w.incoming w.creditor w.original w.special,
               BoundaryC.M2723.rival w.incoming w.creditor w.original w.special) := rfl

theorem momentR2 (prior pact receipt : Bool) :
    moment prior pact receipt =
      (BoundaryC.M2738.positive prior pact receipt, BoundaryC.M2738.rival prior pact receipt) := rfl

theorem effectiveR2 (c : Clauses) :
    c.effective = SarbashR2.effective2755 c.offered c.refused := rfl

theorem readingsR2 (c : Clauses) :
    (c.contextual,c.printed) = SarbashR2.pair2755 c.subsidiary c.effective ∧
    (c.contextual,c.printed) = (BoundaryC.M2755.positive c.subsidiary c.effective,
                               BoundaryC.M2755.rival c.subsidiary c.effective) ∧
    (c.residual,c.cautious) = (BoundaryC.M2761.positive c.offered c.refused c.subsidiary,
                               BoundaryC.M2761.rival c.offered c.refused c.subsidiary) ∧
    c.blocked = SarbashR2.blocked (.M2755 c.subsidiary c.effective) := by
  unfold Clauses.contextual Clauses.printed
  refine ⟨?_,?_,rfl,rfl⟩
  all_goals cases c.subsidiary <;> cases c.effective <;> rfl

theorem narrowR2 (c : Clauses) :
    c.narrow = R2Extension.narrow c.subsidiary c.offered c.refused := by
  unfold Clauses.narrow R2Extension.narrow
  rw [← effectiveR2]
  unfold Clauses.contextual Clauses.printed Clauses.blocked
  cases c.subsidiary <;> cases c.effective <;> rfl

theorem enlargedR2 (c : Clauses) :
    c.enlarged = R2Extension.enlarged c.subsidiary c.offered c.refused := by
  unfold Clauses.enlarged
  rw [narrowR2]
  rfl

theorem priorityR2 (c : Clauses) :
    (∃ m, Realizes c m) ↔
      (∃ j s f, SarbashR2.modes2755 c.subsidiary c.effective j s f = true) := by
  rw [(threeModes c).1]
  exact (SarbashR2.priority2755 c.subsidiary c.offered c.refused).1.symm



theorem comparisonR2 (h : History) (p : Premises) (c : Clauses)
    (same : (evaluate h p).comparison? = some c) :
    Ready (evaluate h p) ∧ BusinessGround (evaluate h p) c ∧
    R2Extension.allowed c.offered c.refused = true ∧
    resolve p c ≠ .releaseOpen ∧
    (c.contextual,c.printed) = SarbashR2.pair2755 c.subsidiary
      (SarbashR2.effective2755 c.offered c.refused) ∧
    c.narrow = R2Extension.narrow c.subsidiary c.offered c.refused ∧
    c.enlarged = R2Extension.enlarged c.subsidiary c.offered c.refused := by
  obtain ⟨phase,allowed,known⟩ := (comparisonGate _ _).mp same
  obtain ⟨ready,business⟩ := (acceptanceIff _ _).mp phase
  exact ⟨ready,business,allowed,known,(readingsR2 c).1,narrowR2 c,enlargedR2 c⟩



theorem oldInputR2 (r : Result) (v sent elapsed approved : Bool)
    (shared : r.oldCoverRefusal? = some v) :
    ∃ c, r.comparison? = some c ∧ r.exited = some (!v) ∧
      SarbashR2.oldCover ⟨c.subsidiary,c.offered,c.refused,sent,elapsed,approved⟩ =
        some (.M1865 v sent elapsed approved) := by
  obtain ⟨c,hc,offered,decline,exited⟩ := (oldCoverInputIff r v).mp shared
  exact ⟨c,hc,exited,by simp [SarbashR2.oldCover,offered,decline]⟩

end Life.Transfer.Bridge
