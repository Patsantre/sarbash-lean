import Dogma.InjuryRepair
set_option autoImplicit false
namespace Dogma.Injury.Value.Repair
open Obligations.Damages (Trading)
open Position



def decideBill (v : Scope) (a : Asset) (g : Ground) (s : Moment) (es : List Action)
    (t : Trading) (paid : Nat) : Option Nat := do
  let n ← review a g s es
  if t.actualCosts==(entries es).overhead then some (bill v n t paid) else none

def Balanced (a : Asset) (es : List Action) (t : Trading) (paid more : Nat) :=
  a.whole+t.expectedRevenue+(entries es).spending+(entries es).overhead ≤
    a.left+(entries es).restored+t.actualRevenue+t.expectedCosts+paid+more

theorem overview (v a g s es t p n) : decideBill v a g s es t p=some n ↔
    ∃ d, review a g s es=some d ∧ t.actualCosts=(entries es).overhead ∧ bill v d t p=n := by
  simp [decideBill,bind,Option.bind_eq_some,and_assoc]

theorem restores (a g s es t p n) : decideBill .combined a g s es t p=some n ↔
    (∃ d, review a g s es=some d) ∧ t.actualCosts=(entries es).overhead ∧
    Balanced a es t p n ∧ ∀ m, Balanced a es t p m → n≤m := by
  have eq (d) (ok : review a g s es=some d) (b : t.actualCosts=(entries es).overhead)
      (z) : sufficient d t p z ↔ Balanced a es t p z := by
    obtain ⟨_,_,_,_,_,_,_,_,_,e⟩ := (accepted ..).mp ok
    unfold sufficient Balanced
    omega
  rw [overview]
  constructor
  · rintro ⟨d,h,u,r⟩
    obtain ⟨k,f⟩ := (least ..).mp r
    exact ⟨⟨d,h⟩,u,(eq d h u n).mp k,fun m v => f m ((eq d h u m).mpr v)⟩
  · rintro ⟨⟨d,h⟩,u,k,f⟩
    exact ⟨d,h,u,(least ..).mpr ⟨(eq d h u n).mpr k,fun m v => f m ((eq d h u m).mp v)⟩⟩

theorem unchanged (a g s es t p) (h : t.expectedCosts+t.actualRevenue≤t.expectedRevenue+t.actualCosts) :
    decideBill .separate a g s es t p=decideBill .combined a g s es t p := by
  cases r : review a g s es with
  | none => simp [decideBill,r]
  | some d => simp [decideBill,r,(equality d t p).mpr (Or.inr h)]

theorem sameEvent (a g s es t p n v x y) (h : decideBill v a g s es t p=some n)
    (mx : x ∈ es) (my : y ∈ es) (e : x.event=y.event) (d : x.role=.trading) :
    y.role=.trading := by
  obtain ⟨_,u,_⟩ := (overview ..).mp h
  rw [← once _ _ _ _ _ u x y mx my e]
  exact d
end Dogma.Injury.Value.Repair
