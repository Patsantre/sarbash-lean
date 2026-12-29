import Dogma.RecoveryLink




set_option autoImplicit false
namespace Dogma.Redress.Release.Worth
open Exchange.Batch (Entries seen)

theorem reversed (c ys t z w)
    (i : z∈decideAll c ys t .economic .distinct)
    (j : w∈decideAll c ys t .both .distinct)
    (closed : c.facts.complete=.yes) :
    let x := paid c.facts ys t
    (z.covered=false ∧ w.covered=true) ↔
      c.exception=.ordinary ∧ x.separateLoss=0 ∧ 0<x.fine ∧ x.fine≤x.forFine := by
  have q := quotation _ _ _ _ _ j closed
  dsimp only at q ⊢
  rw [←Bool.not_eq_true (b:=z.covered),applies _ _ _ _ _ _ i closed,
    economic_iff,q]
  simp only [if_neg (by decide : Direction.distinct≠.joined),Nat.add_zero]
  cases c.exception <;> simp <;> omega

theorem directions (c ys t z w)
    (i : z∈decideAll c ys t .economic .distinct)
    (j : w∈decideAll c ys t .both .distinct)
    (closed : c.facts.complete=.yes) :
    let x := paid c.facts ys t
    z.covered≠w.covered ↔
      c.exception=.ordinary ∧
      ((0<x.separateLoss ∧ x.separateLoss≤x.forLoss ∧ x.forFine<x.fine) ∨
       (x.separateLoss=0 ∧ 0<x.fine ∧ x.fine≤x.forFine)) := by
  have q : z.covered≠w.covered ↔
      z.covered=true ∧ w.covered=false ∨ z.covered=false ∧ w.covered=true := by
    cases z.covered <;> cases w.covered <;> decide
  have f := difference _ _ _ _ _ i j closed
  have g := reversed _ _ _ _ _ i j closed
  dsimp only at f g ⊢
  rw [q,f,g,and_or_left]

namespace Retention
def returned (c : Case) (xs : Entries) (t : Moment) :=
  volume (refund c.facts) c.facts.reckoning (seen xs t)




def still (c : Case) (xs : Entries) (t : Moment) (net : Bool) :=
  !net || returned c xs t==0

structure View where
  account : Outcome
  net : Bool
  may : Bool
  deriving Repr, DecidableEq

def paths (c : Case) (xs : Entries) (t : Moment) (a : Reading) (v : Direction)
    (policy : Evidence) :=
  (decideAll c xs t a v).bind fun z =>
    policy.options.map fun net => View.mk z net (z.canAsk && still c xs t net)

theorem answers (c xs t a v p z b w) :
    ⟨z,b,w⟩ ∈ paths c xs t a v p ↔
      z∈decideAll c xs t a v ∧ p.allows b=true ∧
      (w=true ↔ z.covered=false ∧ z.nature=true ∧ z.reciprocal=.pass ∧
        (b=false ∨ returned c xs t=0)) := by
  simp only [paths,Dogma.Joint.collect,List.mem_map,View.mk.injEq]
  constructor
  · rintro ⟨j,m,h,f,rfl,rfl,rfl⟩
    exact ⟨m,(Evidence.option_iff ..).mp f,by
      simp [still,((result ..).mp m).2.2.2.2,and_assoc]⟩
  rintro ⟨m,n,h⟩
  refine ⟨z,m,b,(Evidence.option_iff ..).mpr n,rfl,rfl,?_⟩
  apply Bool.eq_iff_iff.mpr
  simp [h,still,((result ..).mp m).2.2.2.2,and_assoc]

theorem stays (c xs t a v p z b w) (h : ⟨z,b,w⟩ ∈ paths c xs t a v p)
    (k : w=true) (d : b=true) :
    returned c xs t=0 ∧ z.canAsk=true := by
  obtain ⟨m,_,j⟩ := (answers ..).mp h
  obtain ⟨f,g,r,u⟩ := j.mp k
  exact ⟨u.resolve_left (by simp [d]), ((result ..).mp m).2.2.2.2.mpr ⟨f,g,r⟩⟩

end Retention
end Dogma.Redress.Release.Worth
