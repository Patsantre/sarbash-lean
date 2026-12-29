import Dogma.LossRegister



set_option autoImplicit false
namespace Dogma.Injury.Value.Position
open Obligations.Damages (Trading)
inductive Scope where | separate | combined deriving DecidableEq, Repr

def bill (v : Scope) (a : Nat) (t : Trading) (paid : Nat) :=
  match v with
  | .separate => (calculate a t.shortfall 0 paid).owing
  | .combined => a+t.expectedRevenue+t.actualCosts-(t.expectedCosts+t.actualRevenue+paid)

def sufficient (a : Nat) (t : Trading) (paid n : Nat) :=
  a+t.expectedRevenue+t.actualCosts ≤ t.expectedCosts+t.actualRevenue+paid+n

theorem least (a t p n) : bill .combined a t p=n ↔
    sufficient a t p n ∧ ∀ m, sufficient a t p m → n≤m := by
  simp only [bill,sufficient]
  constructor
  · intro h
    exact ⟨by omega,fun m k => by omega⟩
  · rintro ⟨h,w⟩
    have l := w (a+t.expectedRevenue+t.actualCosts-(t.expectedCosts+t.actualRevenue+p)) (by omega)
    omega

theorem equality (a t p) : bill .separate a t p=bill .combined a t p ↔
    a≤p ∨ t.expectedCosts+t.actualRevenue≤t.expectedRevenue+t.actualCosts := by
  simp only [bill,calculate,Trading.shortfall]
  omega

theorem gap (a t p) :
    bill .separate a t p=bill .combined a t p+
      min (a-p) (t.expectedCosts+t.actualRevenue-(t.expectedRevenue+t.actualCosts)) := by
  simp only [bill,calculate,Trading.shortfall]
  omega

theorem restore (a t p) (h : t.expectedCosts+t.actualRevenue≤t.expectedRevenue+t.actualCosts) :
    (calculate a t.shortfall 0 p).owing=bill .combined a t p ∧
    ∀ n, sufficient a t p n ↔ (calculate a t.shortfall 0 p).owing≤n := by
  have e := (equality a t p).mpr (Or.inr h)
  change (calculate a t.shortfall 0 p).owing=bill .combined a t p at e
  exact ⟨e,fun n => by rw [e];simp only [bill,sufficient];omega⟩
end Dogma.Injury.Value.Position
