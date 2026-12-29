import Dogma.IncentiveLimit
import Dogma.NegativeTrials
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Injury.Selection.Incentive
open Obligations.Penalty (DamagesRule)



def net (gain cap due : Nat) := Restraint.Trials.extra gain (min cap due)

def Switch (low high cap gain) := 0<net gain cap low ∧ net gain cap high=0

theorem switch_iff (low high cap gain) :
    Switch low high cap gain ↔ low<gain ∧ gain≤high ∧ gain≤cap := by
  unfold Switch net Restraint.Trials.extra
  omega

theorem someGain (low high cap) :
    (∃ gain, Switch low high cap gain) ↔ low<high ∧ low<cap := by
  constructor
  · rintro ⟨n,h⟩
    have k := (switch_iff ..).mp h; omega
  intro p
  exact ⟨low+1,(switch_iff ..).mpr (by omega)⟩

theorem range (v p d h x y cap) (px : x≤p) (dy : y≤min d h) :
    (∃ gain, Switch (outstanding v .offset p d (some h) x y)
      (outstanding v .cumulative p d (some h) x y) cap gain) ↔
    0<p ∧ 0<d ∧ 0<h ∧ (v=.before ∨ d-p<h) ∧ x+y<p+min d h ∧
      p+(base v .offset p d (some h)).damages-(x+y)<cap := by
  rw [someGain,larger v p d h x y px dy,credited]
  simp only [and_assoc]

theorem constrained (v p d h x y c gain)
    (limit : c≤outstanding v .offset p d h x y) :
    net gain c (outstanding v .offset p d h x y)=
    net gain c (outstanding v .cumulative p d h x y) := by
  have a := weak v p d h x y
  unfold net Restraint.Trials.extra
  omega



theorem excessExample :
    advantage .after 0 4 none 4 0=4 ∧
    advantage .after 0 4 none 0 0=0 := ⟨rfl,rfl⟩

theorem differenceInFact :
    net 6 7 (outstanding .after .offset 2 5 none 0 0)=1 ∧
    net 6 7 (outstanding .after .cumulative 2 5 none 0 0)=0 ∧
    net 6 5 (outstanding .after .offset 2 5 none 0 0)=1 ∧
    net 6 5 (outstanding .after .cumulative 2 5 none 0 0)=1 ∧
    advantage .before 2 5 (some 3) 0 0=2 ∧
    advantage .after 2 5 (some 3) 0 0=0 ∧
    advantage .before 2 5 (some 3) 2 2=1 ∧
    advantage .before 2 5 (some 3) 2 3=0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Dogma.Injury.Selection.Incentive
