import Dogma.InternalOrigin



set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace Dogma.Assumption.Takeover.Internal
open Life Life.Ledger Mixed Compare.D
def right (v : Reading) (y : Nat) : Claim := ⟨3,path v y,3,2,y,0⟩
def complete (n m : Nat) (v : Reading) := v=.part ∨ m=n

theorem booked (n m v y) (pos : 0<m) (cap : m≤n) (bound : y≤m) :
    Ledger.entitlement (terms n) (nBook n m) (cashLine n m) (path v y)=
      (if v=.full ∧ m<n then .error .notSoleFull else .ok (2,y)) := by
  obtain ⟨_,r,g,_,u⟩ := nFigures n m
  rw [Nat.min_eq_right cap] at g u
  have diff : n-m=0 ↔ m=n := by omega
  have z := show (cashLine n m).event.fact = .paid 3 1 2 m from rfl
  have d : (m<n) ↔ m≠n := by omega
  cases v <;> simp [path,full,Ledger.entitlement,attribution,r,g,u,diff,Path.pool,
    show (cashLine n m).bearer = some 3 from rfl,z,terms,VChecks.t,Nat.ne_of_gt pos,
    Nat.not_lt.mpr bound,pure,Except.pure,bind,Except.bind,d]
  all_goals split <;> simp_all

theorem visible (n m v y) (pos : 0<m) (cap : m≤n) (bound : y≤m) :
    (nAnswer n m).review 3 (path v y)=
      (if v=.full ∧ m<n then .error .notSoleFull else .ok (right v y)) := by
  have award := booked n m v y pos cap bound
  by_cases e : v=.full ∧ m<n
  · rw [if_pos e] at award ⊢
    change Model.review (caseN n m).raw VChecks.p (nBook n m) 3 (path v y) = _
    have fit : Model.fits (caseN n m).raw VChecks.p (cashLine n m) (path v y)=true := rfl
    simp [Model.review,Ledger.review,(nFigures n m).1,fit,
      show (cashLine n m).bearer=some 3 from rfl,show (nBook n m).terms=terms n from rfl,
      award,bind,Except.bind]
  rw [if_neg e] at award ⊢
  exact reviewN n m (path v y) rfl 2 y award

theorem fresh (n m v y) (pos : 0<m) (cap : m≤n) (bound : y≤m) :
    E.query (nAnswer n m).rules (nAnswer n m).book 3 (path v y)=
      (if v=.full ∧ m<n then .error .notSoleFull else .ok (right v y)) := by
  have z := nSuccess n m pos
  rw [(Model.graph .. |>.mp z).reading,← E.answer z,visible n m v y pos cap bound]
end Dogma.Assumption.Takeover.Internal
