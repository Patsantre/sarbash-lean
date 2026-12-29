import Dogma.OffsetRegister
set_option autoImplicit false
namespace Dogma.Offset.Register

theorem paid_bound {r : Registry} {s : Ledger} {k n : Nat} (ok : within r s k n=true)
    {c : Claim} (same : r.rights k=some c) : used s k+n ≤ c.b.units := by
  obtain ⟨_,z,a,b⟩ := (within_iff ..).mp ok
  cases Option.some.inj (same.symm.trans a)
  exact b

theorem safePost {r : Registry} {s : Ledger} {c : Change}
    (h : Lawful r s) (a : safe r s c=true) : Lawful r (apply s c) := by
  intro j x own
  have base := h j x own
  cases c with
  | ignored | duplicate | stop => exact base
  | paid k n =>
    by_cases eq : j=k
    · subst j
      have le := paid_bound a own
      simp [used,apply] at *;omega
    · simpa [apply,used,eq] using base
  | net i k l n =>
    simp only [safe,Bool.and_eq_true] at a
    by_cases eq : j=k ∨ j=l
    · have ok : within r s j n=true := by rcases eq with rfl|rfl; exact a.1.2; exact a.2
      have le := paid_bound ok own
      simp only [used,apply,if_pos eq] at *; omega
    · simp only [apply,used,if_neg eq,Nat.add_zero]; exact base

theorem increases (s : Ledger) (c : Change) (i : Key) :
    s.money i ≤ (apply s c).money i ∧ s.offset i ≤ (apply s c).offset i ∧
    (s.seen i=true → (apply s c).seen i=true) := by
  cases c <;> simp [apply,Nat.le_add_right] <;> intro h <;> exact Or.inl h

theorem allSteps {r : Registry} {p : Policy} {s z : Ledger} {es : List Event}
    (h : Sequence r p s es z) (ok : Lawful r s) (i : Key) :
    Lawful r z ∧ s.money i ≤ z.money i ∧ s.offset i ≤ z.offset i ∧
      (s.seen i=true → z.seen i=true) := by
  induction h with
  | nil => exact ⟨ok,Nat.le_refl _,Nat.le_refl _,id⟩
  | @cons s _e _es c z _ a _ ih =>
    obtain ⟨b,x,y,w⟩ := ih (safePost ok a)
    have g := increases s c i
    exact ⟨b,Nat.le_trans g.1 x,Nat.le_trans g.2.1 y,fun h => w (g.2.2 h)⟩

theorem ceiling {r : Registry} {p : Policy} {es : List Event} {t : Moment} {z : Ledger}
    (ok : report r p es t=some z) {i : Key} {c : Claim} (ref : r.rights i=some c) :
    z.money i + z.offset i ≤ c.b.units := by
  have empty : Lawful r {} := by intro j a _; exact Nat.zero_le _
  exact (allSteps ((report_iff ..).mp ok).2 empty i).1 i c ref

theorem balanced {r : Registry} {p : Policy} {s : Ledger} {e : Event} {i a b n : Nat}
    (ok : step r p s e=some (.net i a b n)) :
    let out := apply s (.net i a b n)
    0<n ∧ a ≠ b ∧ s.seen i=false ∧ out.seen i=true ∧
    out.offset a = s.offset a+n ∧ out.offset b=s.offset b+n ∧
    (∀ j, out.money j=s.money j) ∧
    (∀ j, j≠a → j≠b → out.offset j=s.offset j) := by
  have g := ((step_iff ..).mp ok).2
  simp [safe,Bool.and_eq_true] at g
  have pos := ((within_iff ..).mp g.1.2).1
  simp [apply,pos,g.1.1.1,g.1.1.2]
  intro j x y; simp [x,y]

theorem cannotRepeat {r : Registry} {p : Policy} {s z : Ledger} {e u : Event}
    {i a b n c d m : Nat} {es : List Event}
    (first : step r p s e=some (.net i a b n)) (ok : Lawful r s)
    (between : Sequence r p (apply s (.net i a b n)) es z) :
    step r p z u ≠ some (.net i c d m) := by
  have h := allSteps between (safePost ok ((step_iff ..).mp first).2) i
  have seen := h.2.2.2 (balanced first).2.2.2.1
  intro next
  have no := (balanced next).2.2.1
  simp_all

end Dogma.Offset.Register
