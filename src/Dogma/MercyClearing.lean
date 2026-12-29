import Dogma.MercyCondition


set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Dogma.Mercy

theorem forgiven (v a f b c rights xs t n) (ok : reported v a f b c rights xs=some (t,n)) :
    let paid := volume f t (subsequent a.pact xs)
    n=min (f.units-paid) a.pact.remission ∧
      min f.units paid+n≤f.units ∧ (n=0 ↔ f.units≤paid) ∧ t.through c=true := by
  obtain ⟨_,_,_,_,g,z,_,_,q,_,rfl,k⟩ := (reported_iff ..).mp ok
  have u : 0<a.pact.remission := by
    have y := ((positive _ _ _ _ _ _ g.2.2.2.2.2).mp rfl).2.2.1
    omega
  have y := q.2.2.2.1
  simp only [releasable,balance,settle] at k
  dsimp only
  exact ⟨k.symm,by omega,by omega,y⟩

theorem creditOnce (v a f b c rights xs t n)
    (ok : conditioned v a f b c rights xs=some (t,n)) :
    let paid := volume f t (subsequent a.pact xs)
    0<n ∧ paid+n≤f.units ∧ n≤a.pact.remission := by
  obtain ⟨pos,q⟩ := (condition ..).mp ok
  obtain ⟨k,_,_,_⟩ := forgiven _ _ _ _ _ _ _ _ _ ((reported_iff ..).mpr q)
  dsimp only; omega

def cleared (v a f b c rights xs) :=
  (reported v a f b c rights xs).map fun z =>
    (z.1,z.2,settle (f.units-z.2) (volume f c (subsequent a.pact xs)))

theorem account (v a f b c rights xs t n y) :
    cleared v a f b c rights xs=some (t,n,y) ↔
    reported v a f b c rights xs=some (t,n) ∧
    n+y.credited+y.openAmount=f.units ∧
    y.credited+y.extra=volume f c (subsequent a.pact xs) ∧
    (y.openAmount=0 ∨ y.extra=0) := by
  unfold cleared
  cases w : reported v a f b c rights xs with
  | none => simp
  | some z =>
    rcases z with ⟨s,m⟩
    simp only [Option.map,Option.some.injEq,Prod.mk.injEq]
    have g := (forgiven _ _ _ _ _ _ _ _ _ w).2.1
    constructor
    · rintro ⟨rfl,rfl,j⟩
      obtain ⟨u,p,q⟩ := (settle_iff ..).mp j
      exact ⟨⟨rfl,rfl⟩,by omega,p,q⟩
    · rintro ⟨⟨rfl,rfl⟩,u,p,q⟩
      exact ⟨rfl,rfl,(settle_iff ..).mpr ⟨by omega,p,q⟩⟩

namespace Trials
def penalty (n t : Nat) : Item Delivery := ⟨t+20,17,⟨1,t⟩,⟨8,2,3,.money 1,n⟩⟩
def report (xs) (a := immediate) := cleared .contract a fine loan cut [] xs

theorem principalFirst :
    cash [penalty 12 1,pay 100 2]=none ∧
    cash [penalty 1 1,pay 100 2]=some (⟨1,2⟩,11) ∧
    cash [penalty 1 1,pay 70 2,pay 30 3]=some (⟨1,3⟩,11) ∧
    cash [pay 100 2,penalty 1 3]=some (⟨1,2⟩,12) ∧
    report [penalty 12 1,pay 100 2]=some (⟨1,2⟩,0,⟨12,0,0⟩) ∧
    report [penalty 12 1,pay 99 2]=none ∧
    report [penalty 1 1,pay 100 2]=some (⟨1,2⟩,11,⟨1,0,0⟩) ∧
    report [pay 100 2,penalty 1 3]=some (⟨1,2⟩,12,⟨0,0,1⟩) ∧
    report [penalty 1 1,pay 100 2,penalty 2 3] {immediate with pact:={offer with remission:=5}}=
      some (⟨1,2⟩,5,⟨3,4,0⟩) ∧
    report [penalty 1 1,pay 100 2] {immediate with penalty:={fine with object:=.money 2}}=none ∧
    report [{penalty 1 1 with deal:=18},pay 100 2]=some (⟨1,2⟩,12,⟨0,0,0⟩) ∧
    report [{penalty 1 1 with what:={(penalty 1 1).what with recipient:=5}},pay 100 2]=
      some (⟨1,2⟩,12,⟨0,0,0⟩) ∧
    report [penalty 2 0,pay 100 2]=some (⟨1,2⟩,12,⟨0,0,0⟩) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Mercy
