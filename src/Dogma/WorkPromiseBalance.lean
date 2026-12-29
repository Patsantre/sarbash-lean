import Dogma.WorkPromiseTests
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Dogma.Personal.WorkPromise

theorem balance {c h p g t z} (ok : evaluate c h p g t=some z) :
    z.share.prior.b.units + p.event.what.units =
      h.debt.due + z.balance.excessP ∧
    (z.share.prior.b.units=0 ↔
      h.debt.due≤p.event.what.units ∧ h.debt.due≤z.request.qty) := by
  obtain ⟨_,amt,price,_,_,over,_⟩ := extent ok
  constructor
  · omega
  · rw [←Nat.le_min, Nat.min_comm, ←amt]
    omega

namespace Tests
def atPoint (n i j : Nat) :=
  (evaluate (cap (some 7) 2) claim
    {pay n with event:={(pay n).event with time:=⟨3,i⟩}} {} ⟨3,j⟩).map fun z =>
      (z.share.prior.b.units,z.share.acquired.b.units,z.balance.excessP,z.share.atDate)

theorem cutOff :
    atPoint 9 5 4=none ∧ atPoint 9 4 5=none ∧
    atPoint 9 5 5=some (4,5,4,⟨3,5⟩) ∧ atPoint 9 5 9=atPoint 9 5 5 ∧
    atPoint 4 5 5=some (5,4,0,⟨3,5⟩) ∧ atPoint 5 5 5=some (4,5,0,⟨3,5⟩) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Personal.WorkPromise
