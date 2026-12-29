import Dogma.UnlikeChoiceTests



set_option autoImplicit false
namespace Dogma.UnlikeChoice.Exact
open Alternative MixedElection MixedElection.History

def shared (h : History) : Option Finding :=
  let x := run h .speechFirst
  if x = run h .transferFirst then x else none

theorem shared_iff (h f) :
    shared h = some f ↔ ∀ o, Ready h ∧ Both.Permitted h o f := by
  simp only [← represented,member]
  constructor
  · intro x
    unfold shared at x
    dsimp only at x
    split at x
    · next g =>
      intro o
      cases o
      · exact x
      · exact g.symm.trans x
    · contradiction
  · intro a
    simp [shared,a]

theorem concise {h f} (x : shared h = some f) : common h = some f.forOld := by
  exact (common_iff ..).mpr fun o => ⟨f,(represented ..).mpr ((shared_iff ..).mp x o),rfl⟩

theorem samePosition {h f} (x : shared h = some f) (a : Act) (o p : Both.Order) :
    inspect h o a = inspect h p a := by
  have eq (u : Both.Order) := (member ..).mp ((represented ..).mpr ((shared_iff ..).mp x u))
  simp only [inspect,eq]

open Tests Both.Examples

theorem amountAlone :
    common agree = some cashClaim ∧ shared agree = none ∧
    shared earlier = some (fixedBan firstBan (t 2)) ∧
    shared mixed = some (bound confirm) ∧
    common granted = some cashClaim ∧ shared granted = none ∧
    (parcel agree cash).acquired.b.units = 100 ∧
    inspect agree .speechFirst cash ≠ inspect agree .transferFirst cash := by
  repeat' first | apply And.intro | rfl | decide

end Dogma.UnlikeChoice.Exact
