import Dogma.Active


set_option autoImplicit false
namespace Dogma.Plural.Active

inductive Priority where | all | first
  deriving Repr, DecidableEq

def blocks (a : FileAt) (d : Person) (cut : Moment) (e h : Letter) :=
  live a d cut h && h.time.earlier e.time

def selected (v : Priority) (a : FileAt) (d : Person) (cut : Moment)
    (es : List Letter) (e : Letter) :=
  live a d cut e && (v == Priority.all || !es.any (blocks a d cut e))

def candidates (v : Priority) (a : FileAt) (d : Person) (cut : Moment) (es : List Letter) :=
  (es.filter (selected v a d cut es)).map (fun e => e.what.creditor)

theorem chosen_iff (v : Priority) (a : FileAt) (d : Person) (cut : Moment)
    (es : List Letter) (p : Person) :
    p ∈ candidates v a d cut es ↔
      ∃ e ∈ es, e.what.creditor = p ∧ live a d cut e = true ∧
        (v = .all ∨ ¬∃ h ∈ es, live a d cut h = true ∧ h.time.earlier e.time = true) := by
  have aux (e : Letter) : (!es.any (blocks a d cut e)) = true ↔
      ¬∃ h ∈ es, live a d cut h = true ∧ h.time.earlier e.time = true := by
    have u (b : Bool) : (!b) = true ↔ ¬b = true := by cases b <;> decide
    rw [u];simp [blocks,List.any_eq_true]
  simp only [candidates,List.mem_map,List.mem_filter,selected,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,aux]
  constructor
  · rintro ⟨e,⟨j,m,k⟩,u⟩;exact ⟨e,j,u,m,k⟩
  · rintro ⟨e,j,u,m,k⟩;exact ⟨e,⟨j,m,k⟩,u⟩

def free (a : FileAt) (d : Person) (cut : Moment) (es : List Letter) :=
  !es.any (live a d cut)
theorem free_iff (a : FileAt) (d : Person) (cut : Moment) (es : List Letter) :
    free a d cut es = true ↔ ∀ e ∈ es, live a d cut e = false := by
  have u (b : Bool) : (!b) = true ↔ ¬b = true := by cases b <;> decide
  rw [free,u];simp [List.any_eq_true]

inductive Address where | choice | only (p : Person) | contested
  deriving Repr, DecidableEq
def resolve : List Person → Address
  | [] => .choice
  | p::ps => if ps.all (· == p) then .only p else .contested

theorem only_iff (xs : List Person) (p : Person) :
    resolve xs = .only p ↔ p ∈ xs ∧ ∀ q ∈ xs, q = p := by
  cases xs with
  | nil => simp [resolve]
  | cons x xs =>
    simp only [resolve,List.all_eq_true,beq_iff_eq]
    split
    · next same =>
      simp [same]
      constructor
      · rintro rfl; exact ⟨Or.inl rfl,rfl,same⟩
      · exact fun h => h.2.1
    · next fail =>
      constructor
      · intro h;contradiction
      · rintro ⟨_,h⟩
        have f := h x (List.mem_cons.mpr (.inl rfl))
        subst x
        exact False.elim (fail (fun q m => h q (List.mem_cons.mpr (.inr m))))

def target (v : Priority) (a : FileAt) (d : Person) (cut : Moment) (es : List Letter) :=
  if free a d cut es then Address.choice else
    match resolve (candidates v a d cut es) with
    | .only p => .only p
    | _ => .contested

theorem voluntary (v : Priority) (a : FileAt) (d : Person) (cut : Moment) (es : List Letter) :
    target v a d cut es = .choice ↔ ∀ e ∈ es, live a d cut e = false := by
  rw [← free_iff]
  unfold target
  cases free a d cut es <;> cases resolve (candidates v a d cut es) <;> simp

theorem claimant (v : Priority) (a : FileAt) (d : Person) (cut : Moment) (es : List Letter)
    (p : Person) : target v a d cut es = .only p ↔ free a d cut es = false ∧
      p ∈ candidates v a d cut es ∧ ∀ q ∈ candidates v a d cut es, q = p := by
  rw [←only_iff]
  unfold target
  cases free a d cut es <;> cases resolve (candidates v a d cut es) <;> simp

end Dogma.Plural.Active
