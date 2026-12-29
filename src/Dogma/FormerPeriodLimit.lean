import Dogma.FormerPeriodBook
set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate.Period

def Bounded (f : Record) (z : State) :=
  z.room ≤ z.basis.value f.cover ∧ z.room ≤ z.debt.value f.cover

theorem inductionBound (f n s xs z) (h : RecordOf f n s xs z) :
    Bounded f s → Bounded f z := by
  induction h with
  | done => exact id
  | more _ _ next _ ih =>
    intro p
    apply ih
    obtain ⟨d,q⟩ := next
    rcases q with ⟨_,_,k,w⟩|⟨_,k,w⟩
    · unfold Bounded
      rw [w,k,d]
      exact ⟨Nat.le_trans (Nat.min_le_left _ _) p.1,Nat.min_le_right _ _⟩
    · unfold Bounded
      rw [w,k,d]
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem protections (f xs a) (ok : a ∈ decideTerms f xs) :
    a.debt=latest f.original (shown f xs) ∧
    a.limit f ≤ 1000*f.loan.cap ∧ a.limit f ≤ a.basis.value f.cover ∧
    a.limit f ≤ a.debt.value f.cover ∧ a.limit f ≤ a.debt.value .both := by
  have w := inductionBound _ _ _ _ _ ((decide_iff ..).mp ok).2.2.2.2
    ⟨Nat.le_refl _,Nat.le_refl _⟩
  have p : a.limit f ≤ a.room := Nat.min_le_right ..
  exact ⟨sameDebtor _ _ _ ok,Nat.min_le_left ..,Nat.le_trans p w.1,
    Nat.le_trans p w.2,Nat.le_trans (Nat.le_trans p w.2) (included _ _)⟩

theorem withoutConsent (f n s) (x : Edit) (z) (noneGiven : x.row.letter=none)
    (bad : Worse f s x) :
    z ∈ process f n s [x] ↔ check f n x=true ∧ z.debt=x.text ∧ z.basis=s.basis ∧
       z.room=min s.room (x.text.value f.cover) := by
  have one : (vote f.loan (stop f []) x.row).options=[false] := by
    simp [vote,noneGiven,Evidence.options]
    <;> rfl
  simp only [process,one,← adverse f s x z bad]
  cases check f n x <;> simp
  exact eq_comm

theorem future (f : Record) (xs) (x : Edit) (late : f.loan.cut < x.row.version.day) :
    decideTerms f (xs++[x]) = decideTerms f xs := by
  have e : shown f (xs ++ [x]) = shown f xs := by
    induction xs with
    | nil => simp [shown,Nat.not_le_of_gt late]
    | cons a xs ih =>
      unfold shown at *
      change (a :: (xs ++ [x])).filter _ = _
      simp only [List.filter, ih]
  simp only [decideTerms,e]
end Dogma.Personal.Amend.FormerRate.Period
