import Dogma.DamagesComplete


set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace Dogma.Injury.Selection.Awards
open Obligations.Damages.PenaltyRecovery (Remedy)
open Obligations.Penalty (DamagesRule)

structure Limits where
  penalty : Nat
  harm : Nat
  total : Nat
  deriving Repr, DecidableEq

def limits (v : Coverage) (r : DamagesRule) (p d : Nat) : Limits :=
  match r with
  | .exclusive | .choosePenalty => ⟨p,0,p⟩
  | .chooseLoss => ⟨0,d,d⟩
  | .offset => ⟨p,if v=.received then d else d-p,max p d⟩
  | .cumulative => ⟨p,d,p+d⟩

def fits (b : Limits) (f d : Nat) :=
  decide (f≤b.penalty ∧ d≤b.harm ∧ f+d≤b.total)

def room (b : Limits) (k : Remedy) (f d : Nat) :=
  min (if k=.penalty then b.penalty-f else b.harm-d) (b.total-(f+d))

theorem exactly (b k f d n) (valid : fits b f d=true) :
    n≤room b k f d ↔
    fits b (f+if k=.penalty then n else 0) (d+if k=.damages then n else 0)=true := by
  cases k <;> simp [fits,room] at valid ⊢ <;> omega

theorem offset (v f d p l) :
    fits (limits v .offset p l) f d=true ↔
      f≤p ∧ d≤(if v=.received then l else l-p) ∧ f+d≤max p l := by
  simp [limits,fits]



def available (v : Coverage) (r : DamagesRule) (k : Remedy) (p l f d : Nat) :=
  if k=.damages ∧ r=.offset ∧ v=.received then l-(f+d) else room (limits v r p l) k f d

theorem bounded (v r k p l f d) :
    available v r k p l f d ≤ room (limits v r p l) k f d := by
  unfold available
  split
  · next h => obtain ⟨rfl,rfl,rfl⟩ := h; simp [room,limits]; omega
  · exact Nat.le_refl _

theorem offsetAlone (v k p l f d) :
    available v .offset k p l f d=
      sought v k .offset l f d (remaining .after .offset p l none f d) := by
  cases k
  · cases v <;> simp [available,room,limits,sought,remaining,left,base,before,ceiling,Option.elim,
      DamagesRule.split,DamagesRule.remaining] <;> omega
  · cases v
    · rw [(twoPrices p l f d).2]
      simp [available,room,limits]; omega
    · exact (twoPrices p l f d).1.symm

theorem sameSingle (v r k p l f d) (permit : permits r k=true)
    (ok : fits (limits v r p l) f d=true) :
    available v r k p l f d=
      sought v k r l f d (remaining .after r p l none f d) := by
  by_cases o : r=.offset
  · subst r; exact offsetAlone ..
  cases r <;> cases k <;>
    simp [permits,available,room,limits,sought,remaining,left,base,before,ceiling,Option.elim,
      DamagesRule.split,DamagesRule.remaining,fits] at o ok permit ⊢ <;> omega

theorem differentOrder :
    room (limits .received .offset 15 10) .damages 4 0=10 ∧
    available .received .offset .damages 15 10 4 0=6 ∧
    available .received .offset .penalty 15 10 0 10=5 := by decide

theorem withPrior (b k f d extraFee extraHarm) :
    room b k (f+extraFee) (d+extraHarm) ≤ room b k f d := by
  cases k <;> simp [room] <;> omega

theorem exampleOfAuthor :
    room (limits .received .offset 800000 1000000) .damages 800000 0=200000 ∧
    room (limits .received .offset 15 40) .penalty 0 40=0 ∧
    room (limits .received .offset 15 40) .penalty 0 39=1 ∧
    room (limits .accrued .offset 15 40) .damages 0 0=25 ∧
    room (limits .received .offset 15 40) .damages 0 0=40 ∧
    room (limits .received .cumulative 15 40) .penalty 0 40=15 := by decide

end Dogma.Injury.Selection.Awards
