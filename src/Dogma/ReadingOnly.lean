import Dogma.ReadingRestored
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Repeat.Pathway.Cash
open Life Life.Ledger Mixed Revision Integrated Common



theorem anyDue (h q p d k m u) (ok : assess h q p=.due d k m u) :
    h.cash.fromCreditor=0 ∧ h.file.received=h.actual.paid ∧
    h.actual.paid≤h.e.claim.limit ∧ h.returned+u=m ∧ m≤h.e.claim.limit ∧
    (m=h.e.claim.limit ∨ q.trigger=.proportional ∧ m=h.file.received) := by
  obtain ⟨_,cash,_,possible,_,why,_,_,eq⟩ := (assess_iff ..).mp ok
  have parts : h.cash.fromCreditor=0 ∧ h.cash.fromDebtor=h.actual.paid ∧
      h.actual.paid≤h.e.claim.limit := by
    rcases possible with h|⟨_,no,_⟩|⟨_,_,j,_,le,h⟩
    · simp [h] at cash ⊢
      exact ⟨cash,cash ▸ Nat.zero_le _⟩
    · simp at no
    · simp [h] at cash ⊢
      exact ⟨cash,cash ▸ le⟩
  obtain ⟨a,b,c⟩ := parts
  change h.file.received=_ at b
  refine ⟨a,b,c,eq,?_⟩
  cases reading : q.trigger <;> rw [reading,Cause] at why
  · exact ⟨Nat.le_of_eq why.1,.inl why.1⟩
  · exact ⟨Nat.le_of_eq why.1,.inl why.1⟩
  · exact ⟨Nat.le_trans (Nat.le_of_eq (why.2.trans b)) c,.inr ⟨rfl,why.2⟩⟩
  · exact ⟨Nat.le_of_eq why.2,.inl why.2⟩
  · exact ⟨Nat.le_of_eq why.2.2,.inl why.2.2⟩

theorem byReceipt (h q p d k m u) (ok : assess h q p=.due d k m u)
    (v : q.trigger=.receipt1238 ∨ q.trigger=.fullReceipt ∨ q.trigger=.proportional) :
    0<h.actual.paid ∧ h.returned+u=h.actual.paid := by
  have paid := (anyDue _ _ _ _ _ _ _ ok).2.1
  obtain ⟨_,_,_,_,_,why,_,_,eq⟩ := (assess_iff ..).mp ok
  rw [←paid,eq]
  rcases v with a|a|a <;> rw [a,Cause] at why
  · exact ⟨why.2.1,why.1.trans why.2.2.symm⟩
  · exact ⟨why.1,why.2.2.trans why.2.1.symm⟩
  · exact why
end Dogma.Repeat.Pathway.Cash
