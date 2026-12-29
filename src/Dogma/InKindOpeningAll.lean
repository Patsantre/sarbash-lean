import Dogma.InKindOpeningQuestion
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.InKindNext.Opening
open Secondary Secondary.Means.Instant Offset



theorem allRows (f : File) (ws : List World) :
    (∃ ls, ws.mapM (row f) = some ls) ↔
    (∀ w ∈ ws, ∃ r, assess f w = some (.amount r)) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.mapM_cons]
    simp only [bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq]
    constructor
    · rintro ⟨_,x,h,y,g,_⟩ v p
      rcases List.mem_cons.mp p with e | m
      · subst v
        obtain ⟨r,k,_⟩ := (row_iff ..).mp h
        exact ⟨r,k⟩
      · exact ih.mp ⟨y,g⟩ v m
    · intro h
      obtain ⟨r,k⟩ := h w (by simp)
      obtain ⟨y,g⟩ := ih.mpr (fun v p => h v (List.mem_cons_of_mem _ p))
      exact ⟨_,_,(row_iff ..).mpr ⟨r,k,rfl⟩,y,g,rfl⟩

theorem answered_iff (f) : (∃ e, inquire f = some e) ↔
    ∀ w, Fits f.book.facts w → ∃ r, assess f w = some (.amount r) := by
  have k := allRows f (worlds f.book.facts)
  simp only [worlds_iff] at k
  rw [←k]
  cases h : List.mapM (row f) (worlds f.book.facts) <;> simp [inquire,h]

theorem answer_iff (f e) : inquire f = some e ↔
    (∀ w, Fits f.book.facts w → ∃ r, assess f w = some (.amount r)) ∧
    ∀ b, e.allows b = true ↔ ∃ w z, Entitled f w z ∧ answerAt f.n z = b := by
  constructor
  · exact fun h => ⟨(answered_iff f).mp ⟨e,h⟩,decision h⟩
  · rintro ⟨k,p⟩
    obtain ⟨d,h⟩ := (answered_iff f).mpr k
    have eq (b : Bool) := (decision h b).trans (p b).symm
    have y := eq true
    have n := eq false
    have : d = e := by cases e <;> cases d <;> simp [Evidence.allows] at y n ⊢
    exact this ▸ h

theorem certain_iff (f) : inquire f = some .yes ↔
    (∀ w, Fits f.book.facts w → ∃ r, assess f w = some (.amount r)) ∧
    (∃ w z, Entitled f w z) ∧ ∀ w z, Entitled f w z → f.n ≤ z := by
  rw [answer_iff]
  apply and_congr_right
  intro _
  constructor
  · intro p
    obtain ⟨w,z,g,_⟩ := (p true).mp rfl
    refine ⟨⟨w,z,g⟩,?_⟩
    intro v m k
    by_cases le : f.n ≤ m
    · exact le
    have x := (p false).mpr ⟨v,m,k,by simp [answerAt,le]⟩
    cases x
  · rintro ⟨⟨w,z,h⟩,bound⟩ b
    constructor
    · intro bpos
      have g : b = true := bpos
      exact ⟨w,z,h,by simp [g,answerAt,bound w z h]⟩
    · rintro ⟨v,m,p,rfl⟩
      simpa [Evidence.allows,answerAt] using bound v m p

end Dogma.Assumption.Takeover.InKindNext.Opening
