import Dogma.CessionVotersBridge
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
namespace Dogma.Cession.Public
open Life Life.Ledger Mixed Revision Integrated Compare.D
def forDebtor (n x : Nat) := specimen (caseN n x) {transfer:=.forD x false} (move x)
theorem received (n x k : Nat) (pos : 0 < x) (le : x ≤ n) :
    publicEntry (forDebtor n x) =
      .ok (.title ⟨3,move x,3,2,k,0⟩ .missingTerm) ↔ k=x := by
  have h : publicEntry (forDebtor n x) =
      .ok (.title ⟨3,move x,3,2,x,0⟩ .missingTerm) := by
    refine lift rfl rfl rfl rfl rfl (nSuccess n x pos)
      (show (nAnswer n x).book.lookup 3 = some (cashLine n x) from rfl) ?_ ?_ ?_
    · simp [E.onIssue,Option.any,specimen,Revision.Comparison.Case.input,E.readAt,E.visibleAt,
        cashLine,outlay,VChecks.e,E.status,E.basis,move]
    · exact nPartial n x x pos le (Nat.le_refl _)
    · exact show 0 < x-0 by omega
  rw [h]; simp; exact eq_comm

theorem compare (n x k : Nat) (pos : 0 < x) (le : x ≤ n) :
    (publicEntry (forDebtor n x) = .ok (.title ⟨3,move x,3,2,k,0⟩ .missingTerm)) ↔
    publicEntry (paid n x) = .ok (.title ⟨3,.suretyRight,4,2,k,0⟩ .missingTerm) := by
  rw [received n x k pos le,surety n x k (Nat.lt_of_lt_of_le pos le) pos]
  omega

theorem portion (n x k rest : Nat) (pos : 0 < x) (le : x ≤ n) :
    (publicEntry (forDebtor n x) = .ok (.title ⟨3,move x,3,2,k,0⟩ .missingTerm) ∧
      rest = (splitAt (Trials.claim n) Trials.m x).prior.b.units) ↔
    k = x ∧ k+rest = n := by
  rw [received n x k pos le]
  change k = x ∧ rest = n-x ↔ _
  omega
end Dogma.Cession.Public
