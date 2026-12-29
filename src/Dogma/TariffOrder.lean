import Dogma.TariffLines
set_option autoImplicit false
namespace Dogma.Forfeit.Law.Schedule
open Obligations.Penalty (Tariff)

theorem cappedTest (f r c : Nat) (hr : 0<r) (b : Tariff)
    (zero : (Tariff.mk f r (some c)).scaledAt 0 ≤ b.scaledAt 0)
    (atLast : (Tariff.mk f r (some c)).scaledAt (last f r c) ≤ b.scaledAt (last f r c))
    (next : (Tariff.mk f r (some c)).scaledAt (last f r c+1) ≤ b.scaledAt (last f r c+1))
    (n : Nat) : (Tariff.mk f r (some c)).scaledAt n ≤ b.scaledAt n := by
  let a := Tariff.mk f r (some c)
  change a.scaledAt n≤b.scaledAt n
  by_cases low : f≤c
  · by_cases j : n≤last f r c
    · rw [firstPart _ _ _ 0 low (Nat.zero_le _)] at zero
      rw [firstPart _ _ _ _ low (Nat.le_refl _)] at atLast
      have m : account a n≤account b n :=
        ends _ _ n _ j (Nat.le_trans zero (upper b _)) (Nat.le_trans atLast (upper b _))
      have s : account a n = a.scaledAt n := (firstPart _ _ _ n low j).symm
      have k := Nat.le_trans (monotone a j) (show a.scaledAt (last f r c)≤b.scaledAt (last f r c) by
        rw [show a.scaledAt (last f r c)=_ from firstPart f r c _ low (Nat.le_refl _)]
        exact atLast)
      rw [s] at m
      cases cap : b.totalCap <;>
        simp [Tariff.scaledAt,account,cap] at k m ⊢ <;> omega
    · have h : last f r c<n := by omega
      have z : a.scaledAt n=a.scaledAt (last f r c+1) :=
        (plateau _ _ _ _ hr h).trans (plateau _ _ _ _ hr (Nat.lt_succ_self _)).symm
      rw [z]
      exact Nat.le_trans next (monotone _ h)
  · have q : a.scaledAt n=a.scaledAt 0 := by
      have k : c*10000≤f*10000 := by omega
      simp only [a,Tariff.scaledAt,Option.elim]
      rw [Nat.min_eq_right (Nat.le_trans k (Nat.le_add_right _ _)),Nat.min_eq_right (Nat.le_trans k (Nat.le_add_right _ _))]
    rw [q]
    exact Nat.le_trans zero (monotone _ (Nat.zero_le _))

theorem allBases (a b : Tariff) : a.boundedBy b=true ↔
    ∀ n, a.scaledAt n≤b.scaledAt n := by
  rcases a with ⟨f,r,opt⟩
  by_cases z : r=0
  · subst r
    simp only [Tariff.boundedBy,beq_self_eq_true,Bool.true_or,Bool.and_true,decide_eq_true_eq]
    constructor
    · intro h n
      rw [flat f opt n 0]
      exact Nat.le_trans h (monotone _ (Nat.zero_le _))
    · exact fun h => h 0
  have p : 0<r := by omega
  cases opt with
  | some c =>
    simp [Tariff.boundedBy,z]
    exact ⟨fun h => cappedTest f r c p b h.1 h.2.1 h.2.2,
      fun h => ⟨h 0,h _,h _⟩⟩
  | none =>
    simp [Tariff.boundedBy,z]
    constructor
    · rintro ⟨zero,h,le⟩ n
      have a := Nat.mul_le_mul_left n le
      cases e : b.totalCap with
      | some c => simp [e,Option.isNone] at h
      | none =>
        simp [Tariff.scaledAt,e] at zero ⊢
        exact Nat.add_le_add zero a
    · intro h
      obtain ⟨none,sl⟩ := uncappedTest f r p b h
      exact ⟨h 0,by rw [none];rfl,sl⟩
end Dogma.Forfeit.Law.Schedule
