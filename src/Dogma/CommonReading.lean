import Init


set_option autoImplicit false
namespace Dogma.CommonReading

inductive Verdict (α : Type) where
  | empty
  | missing
  | differs
  | one (x : α)
  deriving Repr, DecidableEq

variable {α β : Type}

def Complete (xs : List α) (q : α → Option β) :=
  ∀ x ∈ xs, q x ≠ none

def ask [DecidableEq β] (xs : List α) (q : α → Option β) : Verdict β :=
  match xs with
  | [] => .empty
  | y::ys =>
    match q y with
    | none => .missing
    | some a =>
      if ys.all (fun x => decide (q x ≠ none)) then
        if ys.all (fun x => decide (q x = some a)) then .one a else .differs
      else .missing

variable [DecidableEq β]

theorem empty (xs : List α) (q : α → Option β) : ask xs q = .empty ↔ xs = [] := by
  cases xs with
  | nil => simp [ask]
  | cons y ys =>
    cases h : q y with
    | none => simp [ask,h]
    | some a => simp only [ask,h]; split <;> (try split) <;> simp

theorem missing (xs : List α) (q : α → Option β) :
    ask xs q = .missing ↔ ¬Complete xs q := by
  cases xs with
  | nil => simp [ask,Complete]
  | cons y ys =>
    cases h : q y with
    | none => simp [ask,h,Complete]
    | some a =>
      simp only [ask,h,List.all_eq_true,decide_eq_true_eq]
      split
      · next j => split <;> simp [Complete,h] <;> exact j
      next j => simp [Complete,h,j]

theorem one (xs : List α) (q : α → Option β) (b : β) :
    ask xs q = .one b ↔ (∃ x, x ∈ xs) ∧ ∀ x ∈ xs, q x = some b := by
  cases xs with
  | nil => simp [ask]
  | cons y ys =>
    have live : ∃ x, x ∈ y::ys := ⟨y,.head _⟩
    rw [and_iff_right live]
    cases h : q y with
    | none => simp [ask,h]
    | some a =>
      simp only [ask,h,List.all_eq_true,decide_eq_true_eq]
      constructor
      · split
        · next _ =>
          split
          · next e =>
            intro u
            cases u
            intro z m
            exact (List.mem_cons.mp m).elim (fun j => j.symm ▸ h) (e z)
          · simp
        · simp
      intro k
      have j := k y (.head _)
      rw [h] at j
      cases j
      have g : ∀ x ∈ ys, q x = some b := fun x p => k x (.tail _ p)
      rw [if_pos (show ∀ x ∈ ys, q x ≠ none from fun x p => by rw [g x p]; simp),if_pos g]

theorem differs (xs : List α) (q : α → Option β) :
    ask xs q = .differs ↔ Complete xs q ∧
      ∃ x ∈ xs, ∃ y ∈ xs, q x ≠ q y := by
  constructor
  · intro k
    have t : Complete xs q := by
      apply Classical.byContradiction
      intro j
      have z := (missing ..).mpr j
      rw [k] at z
      contradiction
    refine ⟨t,?_⟩
    cases xs with
    | nil => contradiction
    | cons h tl =>
      cases e : q h with
      | none => exact (t h (.head _) e).elim
      | some a =>
        apply Classical.byContradiction
        intro deny
        have z := (one (h::tl) q a).mpr ⟨⟨h,.head _⟩,by
          intro y m
          rw [← e]
          exact Classical.byContradiction (fun ne => deny ⟨y,m,h,.head _,ne⟩)⟩
        rw [k] at z
        contradiction
  rintro ⟨g,x,v,y,u,w⟩
  cases e : ask xs q with
  | empty => rw [(empty ..).mp e] at v; contradiction
  | missing => exact ((missing ..).mp e g).elim
  | differs => rfl
  | one a =>
    have h := ((one ..).mp e).2
    exact (w ((h x v).trans (h y u).symm)).elim

end Dogma.CommonReading
