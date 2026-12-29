import Dogma.ForfeitLaw


set_option autoImplicit false
namespace Dogma.Forfeit.Law.Schedule
open Obligations.Penalty (Tariff)

theorem monotone (a : Tariff) {m n : Nat} (h : m≤n) :
    a.scaledAt m≤a.scaledAt n := by
  have e := Nat.mul_le_mul_right a.dailyBps h
  cases k : a.totalCap <;> simp [Tariff.scaledAt,k] <;> omega

theorem upper (a : Tariff) (m : Nat) : a.scaledAt m≤account a m := by
  cases k : a.totalCap <;> simp [Tariff.scaledAt,k,account] <;> omega



theorem ends (a b : Tariff) (n last : Nat) (q : n≤last)
    (e : account a 0≤account b 0) (l : account a last≤account b last) :
    account a n≤account b n := by
  simp only [account,Nat.zero_mul,Nat.add_zero] at e l ⊢
  by_cases slow : a.dailyBps≤b.dailyBps
  · have g := Nat.mul_le_mul_left n slow;omega
  · have g := Nat.mul_le_mul_left (last-n) (Nat.le_of_not_ge slow)
    have m (x : Nat) : last*x=n*x+(last-n)*x := by
      have h : n+(last-n)=last := by omega
      exact (congrArg (fun i => i*x) h).symm.trans (Nat.add_mul _ _ _)
    rw [m a.dailyBps,m b.dailyBps] at l
    omega

theorem uncappedTest (f r : Nat) (hr : 0<r) (b : Tariff)
    (ok : ∀ n, (Tariff.mk f r none).scaledAt n ≤ b.scaledAt n) :
    b.totalCap=none ∧ r≤b.dailyBps := by
  have no : b.totalCap=none := by
    cases h : b.totalCap with
    | none => rfl
    | some c =>
      have a := ok (c*10000+1)
      have d := Nat.le_mul_of_pos_right (c*10000+1) hr
      simp [Tariff.scaledAt,h] at a
      omega
  refine ⟨no,?_⟩
  by_cases e : r≤b.dailyBps
  · exact e
  · let n := b.fine*10000+1
    have a := ok n
    have d := Nat.mul_le_mul_left n (show b.dailyBps+1≤r by omega)
    rw [Nat.mul_add,Nat.mul_one] at d
    simp [Tariff.scaledAt,no] at a
    omega

def last (f r c : Nat) := (c-f)*10000/r

theorem firstPart (f r c n : Nat) (low : f≤c) (p : n≤last f r c) :
    (Tariff.mk f r (some c)).scaledAt n=account (Tariff.mk f r (some c)) n := by
  have less := Nat.le_trans (Nat.mul_le_mul_right r p) (Nat.div_mul_le_self ((c-f)*10000) r)
  simp [Tariff.scaledAt,account];omega

theorem plateau (f r c n : Nat) (pos : 0<r) (p : last f r c<n) :
    (Tariff.mk f r (some c)).scaledAt n=c*10000 := by
  have over := (Nat.div_lt_iff_lt_mul pos).mp p
  simp [Tariff.scaledAt];omega
end Dogma.Forfeit.Law.Schedule
