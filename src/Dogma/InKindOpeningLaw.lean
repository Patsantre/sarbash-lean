import Dogma.InKindOpening
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.InKindNext.Opening
open Secondary Secondary.Means.Instant Offset

theorem spent_iff (f w) : assess f w = some .spent ↔
    ∃ n a b, Basis f w n a b ∧ stock f a = 0 := by
  rw [assess_iff]
  apply exists_congr; intro n; apply exists_congr; intro a; apply exists_congr; intro b
  apply and_congr_right; intro _
  by_cases h : stock f a = 0 <;> by_cases g : stock f a < f.first.what.amount <;>
    by_cases k : stock f a < n <;> simp [grade,g,k,h]

theorem tooMuch_iff (f w k) : assess f w = some (.tooMuch k) ↔
    ∃ n a b, Basis f w n a b ∧ 0 < stock f a ∧ stock f a < f.first.what.amount ∧ stock f a = k := by
  rw [assess_iff]
  apply exists_congr; intro n; apply exists_congr; intro a; apply exists_congr; intro b
  apply and_congr_right; intro _
  by_cases h : stock f a = 0
  · simp [grade,h]
  by_cases g : stock f a < f.first.what.amount
  · simp [grade,h,g,Nat.pos_iff_ne_zero]
  simp [grade,h,g]
  split <;> simp

def Slice (f : File) (w : World) (n : Nat) (a b : Register.Ledger) :=
  Basis f w n a b ∧ 0 < stock f a ∧ f.first.what.amount ≤ stock f a ∧ n ≤ stock f a

theorem amount_iff (f w r) : assess f w = some (.amount r) ↔
    ∃ n a b, Slice f w n a b ∧ describe f w n a b = r := by
  rw [assess_iff]
  apply exists_congr; intro n; apply exists_congr; intro a; apply exists_congr; intro b
  simp only [Slice,and_assoc]
  apply and_congr_right; intro _
  by_cases h : stock f a = 0 <;> by_cases g : stock f a < f.first.what.amount <;>
    by_cases k : stock f a < n <;>
    simp [grade, Nat.pos_iff_ne_zero,← Nat.not_lt,g,k,h]

theorem separate {f w n a b} (h : Basis f w n a b) :
    (cross f).b.key ≠ (main f).b.key ∧ w.owns = true := by
  obtain ⟨_,_,_,right,_,_,_,_,_,sep,_⟩ := h.1
  have u := h.2.2.2.1.1
  simp [right,Evidence.allows] at u
  exact ⟨sep,u⟩

theorem conserve {f w n a b} (h : Basis f w n a b) :
    stock f a + Register.used a (main f).b.key = (main f).b.units ∧
    stock f b + Register.used b (main f).b.key = (main f).b.units ∧
    Register.room a (cross f) + Register.used a (cross f).b.key = (cross f).b.units ∧
    Register.room b (cross f) + Register.used b (cross f).b.key = (cross f).b.units ∧
    stock f b + reduction f a b = stock f a := by
  have sa := Quota.safeAccount _ _ _ _ _ _ ((at_iff ..).mpr h.2.1) (separate h).1
  have sb := Quota.safeAccount _ _ _ _ _ _ ((at_iff ..).mpr h.2.2.1) (separate h).1
  obtain ⟨x,y,_⟩ := h.2.2.2.2
  have u : Register.used a (main f).b.key ≤ Register.used b (main f).b.key :=
    Nat.add_le_add x y
  change Register.used a (main f).b.key ≤ (main f).b.units ∧
      Register.used a (cross f).b.key ≤ (cross f).b.units ∧ _ at sa
  change Register.used b (main f).b.key ≤ (main f).b.units ∧
      Register.used b (cross f).b.key ≤ (cross f).b.units ∧ _ at sb
  simp only [stock,Register.room,reduction]
  omega

theorem available (f w b) :
    free f w b ≤ stock f b ∧ free f w b ≤ Register.room b (cross f) := by
  have h := (Quota.left_iff f.view.quota f.book.facts b w
    (maxNet f.view.repeatRule f.view.law f.book.facts f.cut b w) _).mp (Nat.le_refl _)
  have l := capped f.view.repeatRule f.view.law f.book.facts f.cut b w
  exact ⟨Nat.le_trans h.1 l.1, Nat.le_trans h.1 l.2⟩

theorem balances {f w r} (h : assess f w = some (.amount r)) :
    r.first.principalLeft + (r.first.cash + r.first.net) = (main f).b.units ∧
    r.last.principalLeft + (r.last.cash + r.last.net) = (main f).b.units ∧
    r.last.principalLeft + r.later = r.first.principalLeft ∧
    r.available ≤ r.last.principalLeft ∧ r.available ≤ r.last.oppositeLeft ∧
    f.first.what.amount ≤ r.first.principalLeft ∧
    ∀ z, r.eligible.allows z = true → z ≤ r.last.principalLeft ∧
      z ≤ r.refused ∧ z ≤ f.book.relation.bound := by
  obtain ⟨n,a,b,⟨basis,_,sz,refusal⟩,rfl⟩ := (amount_iff ..).mp h
  obtain ⟨start,finish,_,_,delta⟩ := conserve basis
  obtain ⟨left,right⟩ := available f w b
  refine ⟨start,finish,delta,left,right,sz,?_⟩
  intro z ok
  have g := notSpent f.view.treatment (stock f a) n (reduction f a b) (free f w b) 0
    f.book.relation.bound z refusal (by omega) ok
  change z ≤ stock f b ∧ z ≤ n ∧ _
  exact ⟨by omega,g.2⟩

theorem noReuse {f w r} (h : assess f w = some (.amount r))
    (exhausted : r.last.oppositeLeft = 0) : r.available = 0 := by
  have lim := (balances h).2.2.2.2.1
  omega

end Dogma.Assumption.Takeover.InKindNext.Opening
