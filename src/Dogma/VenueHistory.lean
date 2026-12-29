import Dogma.VenueExistence



set_option autoImplicit false
namespace Dogma.Venue.History

structure Reading where
  voice : Voice
  choice : Choice
  presume : Bool
  deriving Repr, DecidableEq

variable (r : Reading) (b : Bond) (t : Moment) (xs : List Case)


def covered :=
  Certainty.same b t xs && xs.all fun c =>
    !(answers r.voice r.choice r.presume c).isEmpty

theorem covered_iff : covered r b t xs = true ↔
    Certainty.OneDebt b t xs ∧ ∀ c ∈ xs, isKind c = true ∧
      Existence.Agreement r.voice r.choice c ∧
        ((∃ d, Contains r.voice c d) ∨ Existence.Complete r.voice c) := by
  simp only [covered, Bool.and_eq_true, Certainty.same_iff, List.all_eq_true,
    Bool.not_eq_true', ← Existence.possible (p := r.presume)]
  have present (ys : List Nat) : ys.isEmpty = false ↔ ∃ a, a ∈ ys := by
    cases ys <;> simp [List.isEmpty]
    exact ⟨_, .inl rfl⟩
  simp only [present]


theorem performance_iff (c : Case) (e : Quality.Event) :
    correct r.voice r.choice r.presume c e = true ↔
      Qualifies c.claim e.act ∧ ∃ a, Legal r.voice r.choice r.presume c a ∧ e.place = a := by
  rw [correct_iff]
  exact ⟨fun ⟨q,l⟩ => ⟨q,_,l,rfl⟩, fun ⟨q,_,l,eq⟩ => ⟨q,eq.symm ▸ l⟩⟩


def resolve : Option Nat :=
  match inquire r.voice r.choice r.presume xs with
  | [] => none
  | a :: _ =>
    if Certainty.certain b t r.voice r.choice r.presume xs a then some a else none

theorem resolve_certain (a : Nat) : resolve r b t xs = some a ↔
    Certainty.certain b t r.voice r.choice r.presume xs a = true := by
  unfold resolve
  split
  · next h =>
    constructor
    · intro eq
      cases eq
    · intro k
      rw [Certainty.certain, Bool.and_eq_true] at k
      have mem := Certainty.nonempty _ _ _ _ _ _ _ k.1
      rw [h] at mem
      cases mem
  · next u us h =>
    constructor
    · split
      · next hu =>
        intro eq
        cases eq
        exact hu
      · intro eq
        cases eq
    · intro k
      have mem : u ∈ inquire r.voice r.choice r.presume xs := h.symm ▸ List.mem_cons_self _ _
      obtain ⟨c, hc, law⟩ := (inquire_iff ..).mp mem
      have eq := ((Certainty.certain_iff ..).mp k).2.2 c hc u law
      rw [eq, if_pos k]



def Determines (a : Nat) : Prop :=
  Certainty.OneDebt b t xs ∧
  ∀ c ∈ xs, ∀ u, Legal r.voice r.choice r.presume c u ↔ u = a

theorem resolve_iff (a : Nat) :
    resolve r b t xs = some a ↔ Determines r b t xs a := by
  rw [resolve_certain, Certainty.certain_iff]
  constructor
  · rintro ⟨id, atA, onlyA⟩
    exact ⟨id, fun c hc u => ⟨onlyA c hc u, fun eq => eq.symm ▸ atA c hc⟩⟩
  · rintro ⟨id, spec⟩
    exact ⟨id, fun c hc => (spec c hc a).mpr rfl, fun c hc u => (spec c hc u).mp⟩

theorem unresolved_iff :
    resolve r b t xs = none ↔ ¬ ∃ a, Determines r b t xs a := by
  simp only [← resolve_iff]
  cases resolve r b t xs <;> simp

theorem determined_covered (a : Nat) (h : Determines r b t xs a) :
    covered r b t xs = true := by
  refine (covered_iff ..).mpr ⟨h.1, fun c hc => ?_⟩
  exact (Existence.possible r.voice r.choice r.presume c).mp
    ⟨a, (answers_iff ..).mpr ((h.2 c hc a).mpr rfl)⟩



theorem restrict (ys : List Case) (ne : ys ≠ []) (sub : ∀ c ∈ ys, c ∈ xs)
    (a : Nat) (h : Determines r b t xs a) : Determines r b t ys a :=
  ⟨⟨ne, fun c hc => h.1.2 c (sub c hc)⟩, fun c hc => h.2 c (sub c hc)⟩



def termCases (c : Case) (assent : Evidence) : List Case :=
  assent.options.map fun yes =>
    if yes then c else
      {c with pointers := {c.pointers with written := {c.pointers.written with contract := none}}}

theorem termCases_iff (c : Case) (assent : Evidence) (d : Case) :
    d ∈ termCases c assent ↔
      (assent.allows true = true ∧ d = c) ∨
      (assent.allows false = true ∧
        d = {c with pointers := {c.pointers with written := {c.pointers.written with contract := none}}}) := by
  simp only [termCases, List.mem_map, Evidence.option_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    cases u
    · exact .inr ⟨hu, rfl⟩
    · exact .inl ⟨hu, rfl⟩
  · rintro (⟨hu,rfl⟩ | ⟨hu,rfl⟩)
    · exact ⟨true,hu,rfl⟩
    · exact ⟨false,hu,rfl⟩

end Dogma.Venue.History
