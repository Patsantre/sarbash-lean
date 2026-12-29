import Obligations.AssumedPerformance
import Proofs

set_option autoImplicit false
namespace Compare.A
open Life Life.Model
open Obligations.Surety (Moment)


def stamp (m : Transfer.Mark) : Moment := ⟨m.day,m.order + 1⟩
def atEvent (e : Event) : Moment := stamp (Transfer.mark e)
def justBefore (e : Event) : Moment := ⟨e.day,e.order⟩

def maxSlot : List Event → Nat
  | [] => 0
  | x :: xs => max (x.order + 1) (maxSlot xs)


def close (h : History) : Moment := ⟨h.asOf,maxSlot (visible h)⟩

theorem stamp_order (x y : Transfer.Mark) :
    (stamp x).before (stamp y) = x.precedes y := by
  apply Bool.eq_iff_iff.mpr
  simp [stamp, Moment.before, Transfer.Mark.precedes, Day]
  <;> omega

theorem event_order (x y : Event) :
    (atEvent x).before (atEvent y) = before x y := stamp_order _ _

theorem event_injective (x y : Event) :
    atEvent x = atEvent y ↔ x.day = y.day ∧ x.order = y.order := by
  simp [atEvent,stamp,Transfer.mark]

theorem strict_cut (x e : Event) :
    (justBefore e).before (atEvent x) = false ↔ before x e = true := by
  simp [justBefore,atEvent,stamp,Transfer.mark,Moment.before,before]
  simp only [Day] at *
  omega

theorem in_slots {x : Event} {xs : List Event} (m : x ∈ xs) :
    x.order + 1 ≤ maxSlot xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [maxSlot]
    rcases List.mem_cons.mp m with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem close_iff (h : History) (x : Event) (hx : x ∈ h.events)
    (own : x.debt = h.terms.debt) :
    (close h).before (atEvent x) = false ↔ x.day ≤ h.asOf := by
  constructor
  · simp [close,atEvent,stamp,Transfer.mark,Moment.before]
    exact fun t _ => t
  intro le
  have m : x ∈ visible h := (Timeline.mem_project h x).mpr ⟨hx,own,le⟩
  have bound := in_slots m
  simp [close,atEvent,stamp,Transfer.mark,Moment.before]
  exact ⟨le,fun _ => bound⟩

theorem close_mem (h : History) (x : Event) :
    x ∈ visible h ↔ x ∈ h.events ∧ x.debt = h.terms.debt ∧
      (close h).before (atEvent x) = false := by
  change x ∈ (Timeline.project h).events ↔ _
  rw [Timeline.mem_project]
  exact ⟨fun ⟨m,d,t⟩ => ⟨m,d,(close_iff h x m d).mpr t⟩,
    fun ⟨m,d,t⟩ => ⟨m,d,(close_iff h x m d).mp t⟩⟩

theorem visible_all {h : History} (c : Timeline.Canonical h) :
    visible h = h.events := congrArg History.events ((Timeline.prepare_iff _ _).mp c.fixed).2.2

theorem visible_twice (h : History) : visible (Timeline.project h) = visible h := by
  unfold visible Timeline.project
  simp only [visible]
  induction h.events with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · rename_i p
      rw [List.filter_cons,if_pos p,ih]
    exact ih

theorem current {h : History} (c : Timeline.Canonical h) :
    ∀ x ∈ h.events, (close h).before (atEvent x) = false :=
  fun x m => (close_iff h x m (c.valid.debt m)).mpr (c.horizon x m)

theorem split_mem {α : Type} {x : α} {xs : List α} (m : x ∈ xs) :
    ∃ l r, xs = l ++ x :: r := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨[],as,rfl⟩
    obtain ⟨l,r,h⟩ := ih m
    exact ⟨a :: l,r,by rw [h]; rfl⟩

theorem prefix_cut {h : History} (c : Timeline.Canonical h)
    {l r : List Event} {e : Event} (row : h.events = l ++ e :: r)
    (started : e.fact ≠ .opened) :
    prior h e = ⟨h.terms,e.day,l⟩ ∧ Timeline.Canonical (prior h e) ∧
    (∀ x ∈ (prior h e).events, (justBefore e).before (atEvent x) = false) ∧
    (∀ x ∈ h.events, x ∈ (prior h e).events ↔ (justBefore e).before (atEvent x) = false) := by
  have g := c.valid.atRow _ _ _ row
  have eq : prior h e = ⟨h.terms,e.day,l⟩ := by
    unfold prior
    rw [row,cutAt _ _ _ g.fresh]
  rw [eq]
  refine ⟨rfl,⟨c.valid.initial row (mt g.start.mpr started),
    fun x m => Timeline.before_le (g.ordered x m)⟩,?_,?_⟩
  · exact fun x m => (strict_cut x e).mpr (g.ordered x m)
  intro x m
  rw [strict_cut]
  refine ⟨g.ordered x,fun hx => ?_⟩
  rw [row] at m
  have parts : x ∈ l ∨ x ∈ e :: r := by
    clear g row eq
    induction l with
    | nil => exact Or.inr m
    | cons y ys ih =>
      rcases List.mem_cons.mp m with rfl | z
      · exact Or.inl (List.Mem.head ..)
      exact (ih z).imp (List.mem_cons_of_mem _) id
  rcases parts with hl | hr
  · exact hl
  rcases List.mem_cons.mp hr with rfl | hr
  · simp [before] at hx
  obtain ⟨a,b,hr⟩ := split_mem hr
  have gx := c.valid.atRow (l ++ e :: a) x b (by rw [row,hr,List.append_assoc]; rfl)
  have rev := gx.ordered e (List.mem_append_of_mem_right l (List.Mem.head ..))
  simp [before] at hx rev
  rcases hx with h1|⟨h1,h2⟩ <;> rcases rev with h3|⟨h3,h4⟩ <;> simp only [Day] at * <;> omega

theorem prefix_of_run {i : Input} {a : Answer} (d : Derivation i a)
    {l r : List Event} {e : Event} (row : a.h.events = l ++ e :: r)
    (started : e.fact ≠ .opened) :
    ∃ u v, Ledger.run a.h.terms (qualify a.rules) (.initial a.h.terms) l = .ok u ∧
      Ledger.priorHistory a.h.terms u e = prior a.h e ∧
      Ledger.step a.h.terms (qualify a.rules) u e = .ok v ∧
      Ledger.run a.h.terms (qualify a.rules) v r = .ok a.book ∧
      ∀ x ∈ a.h.events, x ∈ (Ledger.priorHistory a.h.terms u e).events ↔
        (justBefore e).before (atEvent x) = false := by
  obtain ⟨_,_,_,u,v,run,eq,st,rest⟩ := causal d row started
  refine ⟨u,v,run,eq,st,rest,?_⟩
  rw [eq]
  exact (prefix_cut (Timeline.prepared d.prepared) row started).2.2.2

end Compare.A
