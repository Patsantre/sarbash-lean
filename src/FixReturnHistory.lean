import FixReturnClock


set_option autoImplicit false
namespace Revision.DerivedReturn
open Life

def Ahead (x y : Event) := before x y = true ∧ x.id ≠ y.id

inductive Ordered {α : Type} (stamp : α → Event) : List α → Prop where
  | nil : Ordered stamp []
  | cons {x xs} : (∀ y ∈ xs, Ahead (stamp x) (stamp y)) →
      Ordered stamp xs → Ordered stamp (x :: xs)

theorem Ordered.of_rows {α : Type} {stamp : α → Event} {xs : List α}
    (h : ∀ front x rest, xs = front ++ x :: rest → ∀ y ∈ front, Ahead (stamp y) (stamp x)) :
    Ordered stamp xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    constructor
    · intro y m
      obtain ⟨left,right,cut⟩ := Compare.A.split_mem m
      exact h (x :: left) y right (by rw [cut]; rfl) x (.head _)
    · apply ih
      intro front y rest cut u mem
      exact h (x :: front) _ _ (by rw [cut]; rfl) u (.tail _ mem)

theorem Ordered.filter {α : Type} {stamp : α → Event} {xs : List α}
    (h : Ordered stamp xs) (f : α → Bool) : Ordered stamp (xs.filter f) := by
  induction h with
  | nil => exact .nil
  | cons rule _ ih =>
    rw [List.filter_cons]
    split
    · exact .cons (fun y m => rule y (List.mem_filter.mp m).1) ih
    · exact ih

private theorem seen_id {x : Event} {past : List Event} (m : x ∈ past) :
    (past.map Event.id).contains x.id = true := by
  induction past with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp m with rfl|inc
    · simp [List.contains,List.elem]
    · have old := ih inc
      simp [List.contains,List.elem] at old ⊢
      split <;> simp [old]

private theorem core_check {t : Terms} {p : Model.Rules} {past xs : List Event}
    (fr : structureCheck t p past xs = none)
    (unique : duplicate (past.map Event.id) xs = none) :
    Ordered id xs ∧ ∀ x ∈ past, ∀ y ∈ xs, Ahead x y := by
  induction xs generalizing past with
  | nil => exact ⟨.nil,fun _ _ _ m => nomatch m⟩
  | cons x xs ih =>
    rw [structureCheck] at fr
    split at fr
    · contradiction
    next fmt =>
      rw [duplicate] at unique
      split at unique
      · contradiction
      next fresh =>
        obtain ⟨ordered,cross⟩ := ih fr unique
        have early : ∀ y ∈ past, before y x = true := by
          simp only [Revision.format] at fmt
          split at fmt
          · contradiction
          split at fmt
          · contradiction
          next good => simpa [List.all_eq_true] using good
        refine ⟨.cons (cross x (.head _)) ordered,?_⟩
        intro y m z inc
        rcases List.mem_cons.mp inc with rfl|tail
        · exact ⟨early y m,fun eq => fresh (eq ▸ seen_id m)⟩
        · exact cross y (.tail _ m) z tail

theorem base_order {i : Input} {a : Answer} (ok : Revision.evaluate i = .ok a) :
    Ordered id i.story.raw.events := by
  cases h : i.story.raw.events.any (separate i.story.rules) with
  | false =>
    have projection : (principalInput i.story).raw.events = i.story.raw.events := by
      change i.story.raw.events.filter _ = _
      generalize i.story.raw.events = es at h ⊢
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp [List.any] at h
        simp [h.1,ih h.2]
    have d := (Model.graph _ _).mp (accepted ok).1
    have frame := ((Timeline.prepare_iff _ _).mp d.prepared).1
    rw [← projection]
    apply Ordered.of_rows
    intro front x rest cut y m
    have row := frame.atRow front x rest cut
    exact ⟨row.ordered y m,row.fresh y m⟩
  | true =>
    have valid : validate i = none := by
      unfold Revision.evaluate at ok
      split at ok
      · contradiction
      · assumption
    simp only [validate,h,↓reduceIte] at valid
    split at valid
    · contradiction
    next distinct => exact (core_check valid distinct).1

theorem weave_step (e : Event) (es : List Event) (r : Payout) (rs : List Payout) :
    weave (e :: es) (r :: rs) =
      if before e r.event then e :: weave es (r :: rs)
      else r.event :: weave (e :: es) rs := by
  cases h : before e r.event <;> simp [weave,List.takeWhile,List.dropWhile,h]

theorem weave_mem (e : Event) (es : List Event) (rs : List Payout) :
    e ∈ weave es rs ↔ e ∈ es ∨ ∃ r ∈ rs, r.event = e := by
  induction rs generalizing es with
  | nil => simp [weave]
  | cons r rs ih =>
    induction es with
    | nil => simp only [weave,List.takeWhile,List.dropWhile,List.nil_append,List.mem_cons,ih,exists_eq_or_imp]
             simp [eq_comm]
    | cons x xs inner =>
      rw [weave_step]
      split
      · rw [List.mem_cons,inner,List.mem_cons,or_assoc]
      · rw [List.mem_cons,ih]
        simp only [List.mem_cons,exists_eq_or_imp]
        simp [or_assoc,or_comm,or_left_comm,eq_comm]

private theorem transit {x y z : Event} (a : before x y = true) (b : before y z = true) :
    before x z = true := by
  simp [before,Day] at *
  omega

def Compatible (es : List Event) (rs : List Payout) : Prop :=
  ∀ e ∈ es, ∀ r ∈ rs, e.id ≠ r.id ∧ (before e r.event = true ∨ before r.event e = true)

theorem weave_order {es : List Event} {rs : List Payout}
    (old : Ordered id es) (new : Ordered Payout.event rs) (h : Compatible es rs) :
    Ordered id (weave es rs) := by
  induction new generalizing es with
  | nil => exact old
  | @cons r rs later _ ih =>
    induction old with
    | nil =>
      change Ordered id (r.event :: weave [] rs)
      apply Ordered.cons _ (ih .nil (fun _ m => nomatch m))
      intro z m
      rcases (weave_mem ..).mp m with no|⟨s,inc,rfl⟩
      · contradiction
      · exact later s inc
    | @cons e es next tail inner =>
      rw [weave_step]
      split
      next early =>
        refine .cons ?_ (inner (fun x m => h x (.tail _ m)))
        intro z inc
        rcases (weave_mem ..).mp inc with m|⟨s,n,rfl⟩
        · exact next _ m
        · refine ⟨?_,(h e (.head _) s n).1⟩
          rcases List.mem_cons.mp n with rfl|mem
          · exact early
          · exact transit early (later s mem).1
      next notEarly =>
        have after := (h e (.head _) r (.head _)).2.resolve_left notEarly
        refine .cons ?_ (ih (.cons next tail) (fun x m s n => h x m s (.tail _ n)))
        intro z inc
        rcases (weave_mem ..).mp inc with m|⟨s,n,rfl⟩
        · refine ⟨?_,Ne.symm (h z m r (.head _)).1⟩
          rcases List.mem_cons.mp m with rfl|mem
          · exact after
          · exact transit after (next _ mem).1
        · exact later _ n

variable {i : Input} {xs : List Payout} {z : Report}

theorem Valid.input_order (v : Valid i xs z) :
    Ordered Payout.event xs ∧ Compatible i.story.raw.events xs := by
  constructor
  · apply Ordered.of_rows
    intro front r rest cut q m
    have pos := v.position front rest cut
    exact ⟨pos.after q m,pos.distinct q m⟩
  · intro e m r inc
    obtain ⟨front,rest,cut⟩ := Compare.A.split_mem inc
    have pos := v.position front rest cut
    exact ⟨pos.fresh e m,pos.comparable e m⟩

theorem history_ordered (ok : evaluate i xs = .ok z) :
    Ordered id (weave i.story.raw.events xs) ∧ Ordered id z.history := by
  have v := graph.mp ok
  have old := base_order v.run
  obtain ⟨new,cross⟩ := v.input_order
  refine ⟨weave_order old new cross,?_⟩
  rw [Report.history,v.same_visible,v.rows]
  exact weave_order (old.filter _) (new.filter _) (fun e m r inc =>
    cross e (List.mem_filter.mp m).1 r (List.mem_filter.mp inc).1)

theorem history_exact (ok : evaluate i xs = .ok z) (e : Event) :
    e ∈ z.history ↔ e ∈ visible i.story.raw ∨
      ∃ r ∈ xs, r.day ≤ i.story.raw.asOf ∧ r.event = e := by
  have v := graph.mp ok
  simp only [Report.history,weave_mem,v.same_visible,v.visible_iff,and_assoc]

end Revision.DerivedReturn
