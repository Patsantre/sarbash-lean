import Dogma.VendingVisit

set_option autoImplicit false
namespace Dogma.Timing.Vending.Visit

theorem earlier {f t x y} (h : Miss f t y) (a : x ≤ y) : Miss f t x := by
  obtain ⟨b,c⟩ := h
  exact ⟨by omega,fun e p q r => by have := c e p q r; omega⟩



def distinct (x y : Finding) := if x == y then [x] else [x,y]

def verdicts (a : Terms) (f : File) (t : Moment) :=
  if walkUp a f then
    match check f t (some 1),check f t (some 29) with
    | some x,some y => distinct x y
    | _,_ => []
  else []

theorem member (a f t z) : z ∈ verdicts a f t ↔
    Ordinary a f ∧ ((check f t (some 1) = some z) ∨ (check f t (some 29) = some z)) := by
  have h : ready f t 1 = ready f t 29 := by simp [ready]
  unfold verdicts
  by_cases s : walkUp a f = true
  · rw [if_pos s,and_iff_right ((ordinary_iff ..).mp s)]
    simp only [check,Option.bind,h]
    have hit (x y : Finding) : z ∈ distinct x y ↔ x = z ∨ y = z := by
      by_cases g : x = y
      · subst y
        simp [distinct]
        exact eq_comm
      · simp [distinct,g]
        exact or_congr eq_comm eq_comm
    cases ready f t 29 <;> simp [hit]
  · simp [← ordinary_iff,s]

theorem both (a f t z) : z ∈ verdicts a f t ↔ Permitted a f t z := by
  rw [member,check_iff,check_iff]
  constructor
  · rintro ⟨b,⟨r,u,i,v⟩ | ⟨r,u,i,v⟩⟩
    · exact ⟨b,r,i,1,u,by decide,v⟩
    · exact ⟨b,r,i,29,u,by decide,v⟩
  · rintro ⟨b,r,i,k,n,p,v⟩
    refine ⟨b,?_⟩
    by_cases h : z.missed = true
    · exact .inl ⟨r,by decide,i,fun _ => earlier (v.mp h) n,fun _ => h⟩
    · exact .inr ⟨r,by decide,i,fun u => (h u).elim,fun j => v.mpr (earlier j (by omega))⟩

theorem complete (a f t z) : z ∈ verdicts a f t ↔ z ∈ answers a f t := by
  rw [both,exact]

theorem stop (a f t) (r : Record f t) (s : Ordinary a f)
    (h : f.payment.time.day + 30 ≤ t.day) (n : ¬Issued f t) :
    (∃ z, z ∈ verdicts a f t) ∧ ∀ z, z ∈ verdicts a f t ↔ z = ⟨false,true⟩ := by
  have g (z) := (complete a f t z).trans (half a f t r s h n z)
  exact ⟨⟨_,(g _).mpr rfl⟩,g⟩

theorem choices (a f t) : ∃ x y, verdicts a f t = [] ∨ verdicts a f t = [x] ∨
    (verdicts a f t = [x,y] ∧ x.delivered = y.delivered ∧ x.missed = true ∧ y.missed = false) := by
  by_cases h : ∃ z, z ∈ verdicts a f t
  · obtain ⟨z,u⟩ := h
    obtain ⟨s,r,_⟩ := (both ..).mp u
    have x (k) (j : 0 < k) : check f t (some k) = some (finding f t k) := by
      simp [check,(ready_iff ..).mpr ⟨r,j⟩]
    refine ⟨finding f t 1,finding f t 29,?_⟩
    rw [verdicts,if_pos ((ordinary_iff ..).mpr s),x 1 (by decide),x 29 (by decide)]
    dsimp only [distinct]
    split
    · exact .inr (.inl rfl)
    next d =>
      have fst : (finding f t 1).delivered = (finding f t 29).delivered := rfl
      have m : (finding f t 1).missed ≠ (finding f t 29).missed := by
        intro h
        have same : finding f t 1 = finding f t 29 := by
          unfold finding at h ⊢
          simp only [Finding.mk.injEq]
          exact ⟨trivial,h⟩
        exact d ((beq_iff_eq ..).mpr same)
      have imp : (finding f t 29).missed = true → (finding f t 1).missed = true :=
        fun k => (findings _ _ _ _ (x 1 (by decide))).2.mpr
          (earlier ((findings _ _ _ _ (x 29 (by decide))).2.mp k) (by decide))
      refine .inr (.inr ⟨rfl,fst,?_⟩)
      revert m imp
      cases (finding f t 1).missed <;> cases (finding f t 29).missed <;> simp
  · refine ⟨⟨false,false⟩,⟨false,false⟩,.inl ?_⟩
    cases e : verdicts a f t with
    | nil => rfl
    | cons x xs => exact (h ⟨x,by rw [e]; exact List.mem_cons_self ..⟩).elim

end Dogma.Timing.Vending.Visit
