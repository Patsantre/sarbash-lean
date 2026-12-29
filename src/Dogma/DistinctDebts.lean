import Dogma.Allocate


set_option autoImplicit false
namespace Dogma.Destination

structure From (es ys : List Entry) : Prop where
  subset : ∀ e ∈ ys, e ∈ es
  unique : Unique ys

theorem From.filter {es xs : List Entry} (h : From es xs) (p : Entry → Bool) :
    From es (xs.filter p) := by
  refine ⟨fun e m => h.subset e (List.mem_filter.mp m).1,?_⟩
  have u := h.unique
  clear h
  induction u with
  | nil => exact .nil
  | @add e ys a _ ih =>
    simp only [List.filter]
    split
    · exact .add (fun z m => a z (List.mem_filter.mp m).1) ih
    · exact ih

theorem From.self {es : List Entry} (h : Unique es) : From es es :=
  ⟨fun _ m => m,h⟩

theorem From.sec {es xs : List Entry} (h : From es xs) : From es (front xs) := by
  unfold front
  split
  · exact h.filter _
  · exact h

def Available (es : List Entry) : Selection → Prop
  | .stop _ => True
  | .target _ ys => From es ys

theorem throughStage {es : List Entry} (x : ExceptionFacts) {s : Selection}
    (h : Available es s) : Available es (stage x s) := by
  unfold stage
  cases barrier x
  · exact h
  · exact True.intro

theorem dates {es ys : List Entry} (r : Rule) (p : Payment) (n : Nat) (h : From es ys) :
    Available es (byDate r p n ys) := by
  cases u : byDate r p n ys with
  | stop => exact True.intro
  | target a xs =>
    rw [((byDate_iff _ _ _ _ _ _).mp u).1]
    exact h.filter _

theorem defaults {es : List Entry} (r : Rule) (p : Payment) (d : Departures)
    (h : Unique es) : Available es (fallback r p es d) := by
  have u := From.self h
  unfold fallback
  cases r.path <;> dsimp only
  · apply throughStage
    split
    · exact u.sec
    · exact throughStage _ (dates _ _ _ u.sec)
  · apply throughStage
    repeat' first | split | exact True.intro | exact u.sec
  · exact throughStage _ (dates _ _ _ u)

theorem selected (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :
    Available es (select r p es s d) := by
  unfold select
  split
  case inr => exact True.intro
  unfold priority
  split
  · next g =>
    have h := ((applies_iff _ _).mp g).1.2.2.1
    have z := From.self h
    split
    · exact throughStage _ z
    · cases s with
      | absent => exact defaults _ _ _ h
      | only m =>
        simp only [assignment,nominate]
        cases implied r.view p es m
        · exact True.intro
        · exact z.filter _
        · exact defaults _ _ _ h
        · exact True.intro
      | _ => exact True.intro
  · exact True.intro

theorem continued {es : List Entry} (r : Rule) (p : Payment) (d : Departures)
    (h : Unique es) : Available es (nextSelection r p es d) := by
  unfold nextSelection
  split
  · split
    · exact throughStage _ (throughStage _ (From.self h))
    · exact From.self h
  · exact defaults _ _ _ h

theorem separated_append {es ys : List Entry} (h : Unique es) (v : Unique ys)
    (apart : ∀ x ∈ es, ∀ y ∈ ys, x.bond.key ≠ y.bond.key) : Unique (es++ys) := by
  induction h with
  | nil => exact v
  | add a _ ih =>
    rw [List.cons_append]
    exact .add (fun y m => (Joint.append.mp m).elim (a y) (apart _ (List.mem_cons_self _ _) y))
      (ih (fun z w => apart z (List.mem_cons_of_mem _ w)))

theorem include_unpaid {es : List Entry} {xs : List Share} {zs : List Entry}
    (h : From es (xs.map Share.entry)) (v : From (unpaid es xs) zs) :
    From es (xs.map Share.entry ++ zs) := by
  constructor
  · intro z m
    exact (Joint.append.mp m).elim (h.subset z) (fun w =>
      ((unpaid_iff _ _ _).mp (v.subset z w)).1)
  · apply separated_append h.unique v.unique
    intro x a y b
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp a
    exact ((unpaid_iff _ _ _).mp (v.subset y b)).2 t m

theorem run_once (r : Rule) (d : Departures) (n : Nat) (p : Payment)
    (es : List Entry) (s : Selection) (h : Available es s) (hu : Unique es) :
    From es ((run r d n p es s).rows.map Share.entry) := by
  induction n generalizing p es s with
  | zero => exact ⟨(fun _ m => by cases m),.nil⟩
  | succ n ih =>
    simp only [run]
    cases t : settle p s with
    | pending => exact ⟨(fun _ m => by cases m),.nil⟩
    | recorded a xs q =>
      obtain ⟨ys,rfl,g,_⟩ := (settle_iff _ _ _ _ _).mp t
      have u : From es (xs.map Share.entry) := by rw [g.2.2.aligned]; exact h
      dsimp only
      split
      · exact u
      · split
        · exact u
        · dsimp only [prepend]
          rw [List.map_append]
          apply include_unpaid u
          apply ih
          · apply continued
            exact ((From.self hu).filter _).unique
          · exact ((From.self hu).filter _).unique

theorem once (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures)
    (h : Pool p es) : From es ((report r p es s d).rows.map Share.entry) :=
  run_once _ _ _ _ _ _ (selected _ _ _ _ _) h.2.2.1

end Dogma.Destination
