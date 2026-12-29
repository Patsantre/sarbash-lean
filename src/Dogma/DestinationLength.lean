import Dogma.DesignationCases
import Dogma.Carry



set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Dogma.Destination.Length

theorem withoutTail (es : List Entry) (x : Share) (xs : List Share) :
    unpaid es (x::xs) = unpaid (unpaid es [x]) xs := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold unpaid at ih ⊢
    simp at ih
    cases h : (x.entry.bond.key == e.bond.key) <;>
      cases h2 : xs.any (fun z => z.entry.bond.key == e.bond.key) <;>
      simp [List.filter_cons,h,h2,ih]

theorem withoutOther (es : List Entry) (x : Share)
    (h : ∀ y ∈ es, x.entry.bond.key≠y.bond.key) : unpaid es [x]=es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ne := h e (by simp)
    have keep := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    unfold unpaid at keep ⊢
    simp at keep
    simp [List.filter_cons,ne,keep]

theorem removeOne {es : List Entry} (x : Share) (h : Unique es) (member : x.entry ∈ es) :
    principal (unpaid es [x])+x.entry.bond.units=principal es ∧ (unpaid es [x]).length+1=es.length := by
  induction h with
  | nil => simp at member
  | @add e es sep _hu ih =>
    rcases List.mem_cons.mp member with m|m
    · subst e
      have keep := withoutOther es x sep
      unfold unpaid at keep ⊢
      simp at keep
      simp [List.filter_cons,keep,principal]
      omega
    · have ne := (sep _ m).symm
      have tail := ih m
      unfold unpaid at tail ⊢
      simp [List.filter_cons,ne,principal] at tail ⊢
      omega

theorem removeMany (es : List Entry) (xs : List Share) (hu : Unique es)
    (sub : From es (xs.map Share.entry)) :
    principal (unpaid es xs)+principal (xs.map Share.entry)=principal es ∧
    (unpaid es xs).length+xs.length=es.length := by
  induction xs generalizing es with
  | nil =>
    have hk : unpaid es [] = es := by
      clear hu sub
      induction es with
      | nil => rfl
      | cons e es ih =>
        unfold unpaid at ih ⊢
        simp at ih
        simp [List.filter_cons,ih]
    simp [hk,principal]
  | cons x xs ih =>
    have m := sub.subset x.entry (by simp)
    have h := removeOne x hu m
    have other : From (unpaid es [x]) (xs.map Share.entry) := by
      have u := sub.unique
      simp only [List.map_cons] at u
      cases u with
      | add sep tail =>
        constructor
        · intro y hy
          rw [unpaid_iff]
          refine ⟨sub.subset y (List.mem_cons_of_mem _ hy),?_⟩
          intro z hz
          simp at hz
          subst z
          exact sep _ hy
        · exact tail
    have ih' := ih (unpaid es [x]) (((From.self hu).filter _).unique) other
    rw [withoutTail]
    simp only [List.map_cons,List.length_cons,principal]
    omega

theorem stageNo (f : ExceptionFacts) (s : Selection) (h : s ≠ .stop .noProgress) :
    stage f s ≠ .stop .noProgress := by
  unfold stage barrier
  split
  · exact h
  · rename_i zz eq
    simp
    repeat' first | split at eq | cases eq <;> simp

theorem dateNo (r : Rule) (p : Payment) (n : Nat) (es : List Entry) :
    byDate r p n es ≠ .stop .noProgress := by
  unfold byDate
  dsimp
  repeat' first | split | simp

theorem fallbackNo (r : Rule) (p : Payment) (es : List Entry) (d : Departures) :
    fallback r p es d ≠ .stop .noProgress := by
  unfold fallback
  dsimp
  split <;> apply stageNo
  · exact dateNo _ _ _ _
  · repeat' first | split | simp
  · split
    · simp
    · exact stageNo _ _ (dateNo _ _ _ _)

theorem nextNo (r : Rule) (p : Payment) (es : List Entry) (d : Departures) :
    nextSelection r p es d ≠ .stop .noProgress := by
  unfold nextSelection
  split
  · split
    · exact stageNo _ _ (stageNo _ _ (by simp))
    · simp
  · exact fallbackNo _ _ _ _

theorem selectNo (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :
    select r p es s d ≠ .stop .noProgress := by
  unfold select priority assignment nominate
  repeat' first | split | exact fallbackNo _ _ _ _ | apply stageNo | simp

theorem noExhaust {r : Rule} {d : Departures} {n : Nat} {p : Payment}
    {es : List Entry} {sel : Selection} {out : Result}
    (path : PathOf r d n p es sel out)
    (hu : Unique es) (ha : Available es sel) (hn : sel ≠ .stop .noProgress)
    (under : p.units < principal es) (fuel : es.length ≤ n) :
    out.unresolved ≠ some .noProgress := by
  induction path with
  | zero p es v =>
    have he : es = [] := List.length_eq_zero.mp (by omega)
    simp [he,principal] at under
    omega
  | halt issue =>
    intro bad
    simp at bad
    subst_vars
    rcases issue with stopped|⟨a,ys,_,_,reason⟩
    · exact hn stopped
    · split at reason <;> contradiction
  | done => simp
  | held => simp
  | @next n p es v a xs q out part still _continues rest ih =>
    obtain ⟨ys,rfl,g,w⟩ := part
    have full := full_cost _ _ _ ((divide_iff ..).mpr g)
    have part : From es (xs.map Share.entry) := by
      rw [full.2.1]
      exact ha
    have rm := removeMany es xs hu part
    rw [full.2.1] at rm
    have qnew : q < principal (unpaid es xs) := by
      omega
    have ne : 0 < xs.length := by
      have pos := g.1
      rw [←full.2.1] at pos
      cases xs with
      | nil => simp [principal] at pos
      | cons => simp
    have un : Unique (unpaid es xs) := ((From.self hu).filter _).unique
    exact ih un (continued _ _ _ un) (nextNo _ _ _ _) qnew (by omega)

theorem reportNoExhaust (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures)
    (h : Pool p es) (under : p.units < principal es) :
    (report r p es s d).unresolved ≠ some .noProgress :=
  noExhaust ((whole_report _ _ _ _ _ _).mp rfl) h.2.2.1 (selected _ _ _ _ _) (selectNo _ _ _ _ _) under (by omega)

theorem reportNoProgressIffEmpty (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :
    (report r p es s d).unresolved = some .noProgress ↔ es = [] := by
  cases es with
  | nil => simp [report,run]
  | cons e es =>
    simp
    cases ok : enoughToAsk p (e::es) with
    | false =>
      unfold report
      rw [List.length_cons,run]
      unfold select priority
      cases c : consistent s d <;> simp [ok,c,Destination.settle]
    | true =>
      simp [enoughToAsk] at ok
      exact reportNoExhaust _ _ _ _ _ ((pool_iff _ _).mp ok.1.1) ok.2
end Dogma.Destination.Length
