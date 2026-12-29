import Dogma.PledgePriorityTests
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Priority



theorem excludedAmounts (q : Query) (r : Row) (h : r ∈ review q) (n : Nat) :
    r.position ∈ obstructed q.file q.act (planFor q.file n) ↔
      r.availability.still < n ∧ n ≤ r.availability.alone := by
  obtain ⟨e,c,_,_⟩ := (review_iff ..).mp h
  have v := (access_iff ..).mpr c
  have a : (planFor q.file n).claim.quantity=n := rfl
  rw [obstructed_iff,a,←v,←reachable]
  simp only [e,true_and,access]
  omega

namespace Tests
set_option maxRecDepth 17000
set_option maxHeartbeats 4200000

def five := file .collateral 5 2 5 4
def requestTwo := subject five reserve 2
def waiveOne := withRelease requestTwo (give requestTwo.act 1)
def waiveTwo := withRelease requestTwo (give requestTwo.act 2)
def blocked (n : Nat) := (obstructed five requestTwo.act (planFor five n)).length

theorem oneGap :
    results requestTwo=[(3,⟨3,2⟩,⟨3,2⟩,0,some 2)] ∧
    results waiveOne=[(3,⟨3,2⟩,⟨3,2⟩,1,some 1)] ∧
    results waiveTwo=[(3,⟨3,2⟩,⟨3,2⟩,2,some 0)] ∧
    blocked 2=0 ∧ blocked 3=1 ∧ blocked 4=0 ∧ warning waiveTwo=true ∧
    warning (subject five reserve 1)=false ∧
    warning (subject {five with pool:=5} reserve 2)=false := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Personal.Transfer.Collateral.Priority
