import Dogma.CessionPlayback
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Cession.Mail.Outcomes

variable {α : Type} [DecidableEq α]

def agreed (f : Book → Option α) : List (Option Book) → Option α
  | [] => none
  | v::vs => if vs.all (fun w => decide (w.bind f=v.bind f)) then v.bind f else none

theorem unanimous (f : Book → Option α) (xs a) :
    agreed f xs=some a ↔ xs≠[] ∧ ∀ w∈xs,w.bind f=some a := by
  cases xs with
  | nil => simp [agreed]
  | cons u vs =>
    simp only [agreed,List.all_eq_true,decide_eq_true_eq]
    split
    · next e =>
      constructor
      · intro h;refine ⟨by simp,?_⟩
        intro w m
        rcases List.mem_cons.mp m with rfl|j
        · exact h
        exact (e w j).trans h
      · exact fun h => h.2 _ (.head _)
    · next e =>
      refine iff_of_false (by simp) ?_
      intro g
      exact e fun w m => (g.2 _ (.tail _ m)).trans (g.2 _ (.head _)).symm

def answer (r b t xs) (f : Book → Option α) := agreed f (alternatives r b t xs)

theorem every (r b t xs) (f : Book → Option α) (a) : answer r b t xs f=some a ↔
    Trace.Admissible (atDate t xs) ∧
    ∀ p,Consistent b p → ∃ u,play b p (initial r) (atDate t xs)=some u ∧ f u=some a := by
  rw [answer,unanimous]
  constructor
  · rintro ⟨e,h⟩
    have ad : Trace.Admissible (atDate t xs) := by
      apply Classical.byContradiction
      intro bad
      exact e (by simp [alternatives,Trace.ordered_iff,bad])
    exact ⟨ad,fun p g => Option.bind_eq_some.mp (h _ ((reachable ..).mpr ⟨ad,p,g,rfl⟩))⟩
  · rintro ⟨ad,w⟩
    refine ⟨?_,?_⟩
    · intro e
      have h := (reachable r b t xs _).mpr ⟨ad,_,constant b,rfl⟩
      rw [e] at h;cases h
    · intro v m
      obtain ⟨_,p,g,rfl⟩ := (reachable ..).mp m
      exact Option.bind_eq_some.mpr (w _ g)

theorem stopped (r b t xs) (f : Book → Option α) (s : none∈alternatives r b t xs) :
    answer r b t xs f=none := by
  cases e : answer r b t xs f with
  | none => rfl
  | some a =>
    have g := ((unanimous ..).mp e).2 _ s
    cases g

def owner (u : Book) := some u.state.current.b.creditor
def directed (b : Box) (t : Moment) (u : Book) :=
  if datesIn b t u.state.history then some (target b t u.state.first u.state.history) else none
def balance (u : Book) := some u.state.current.b.units
def credited (uid : Key) (u : Book) :=
  match u.log.filter (fun e => e.source.uid==uid) with
  | [e] => some e.recognized
  | _ => none

def figures (u : Book) :=
  (u.state.current.b.creditor,u.state.current.b.units,u.state.toHolder,u.state.toOthers,u.state.ineffective)



structure Answer where
  strict : Option State
  variants : List (Option Book)
  holder : Option Person
  toWhom : Option Person
  remaining : Option Nat
  byNumber : Key → Option Nat

def inspect (r : Right) (b : Box) (t : Moment) (xs : List (Item Action)) : Answer :=
  let ys := alternatives r b t xs
  ⟨review r b t xs,ys,agreed owner ys,agreed (directed b t) ys,agreed balance ys,
    fun n => agreed (credited n) ys⟩

theorem onRecord (r b t xs i n) : (inspect r b t xs).byNumber i=some n ↔
    Trace.Admissible (atDate t xs) ∧
    ∀ p,Consistent b p → ∃ u,play b p (initial r) (atDate t xs)=some u ∧ credited i u=some n :=
  every r b t xs (credited i) n

theorem onSameHistory (r b t xs i n h m) (x : (inspect r b t xs).byNumber i=some n)
    (y : (inspect r b t xs).holder=some h) (z : (inspect r b t xs).remaining=some m) :
    ∃ u,some u ∈ (inspect r b t xs).variants ∧ credited i u=some n ∧ owner u=some h ∧ balance u=some m := by
  obtain ⟨k,w⟩ := (onRecord ..).mp x
  obtain ⟨u,a,d⟩ := w _ (constant b)
  have s := (reachable r b t xs (some u)).mpr ⟨k,_,constant b,a⟩
  exact ⟨u,s,d,((unanimous ..).mp y).2 _ s,((unanimous ..).mp z).2 _ s⟩

end Dogma.Cession.Mail.Outcomes
