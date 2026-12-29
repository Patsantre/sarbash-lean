import Dogma.PluralScenarios



set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Plural.External.Schedule
open Active

structure View where
  address : Person → Address
  chosen : List Wire

def World (x : History) (z : View) :=
  ∃ ys, Dated x ys ∧ Consistent x (trace x ys) (wires x) (picked z.chosen) ∧
    (wires x).filter (picked z.chosen)=z.chosen ∧ z.address=atEnd x (trace x ys)

def worlds (x : History) :=
  (pool x).bind fun ys =>
    (choices x (trace x ys) (wires x)).map fun ws => View.mk (atEnd x (trace x ys)) ws

theorem reachable (x z) (a : Valid x) : z∈worlds x ↔ World x z := by
  simp only [worlds,Joint.collect,List.mem_map]
  constructor
  · rintro ⟨ys,e,ws,h,rfl⟩
    have g := kept x _ _ _ h a.2.2.2.2.2.1
    exact ⟨ys,sound _ _ _ _ e,g.1,g.2,rfl⟩
  · rintro ⟨ys,d,t,g,b⟩
    obtain ⟨fs,e,h⟩ := sameHistory _ _ d
    have v : Consistent x (trace x fs) (wires x) (picked z.chosen) := by
      intro w m r y
      rw [h.1 w m] at y
      exact t w m r y
    refine ⟨fs,e,_,admits _ _ _ _ v,?_⟩
    have c : atEnd x (trace x fs)=z.address := (funext h.2).trans b.symm
    rw [g,c]

theorem present (x) (v : Valid x) : ∃ z, World x z := by
  have e : []∈pool x := omitted ..
  let p := fun w => (dated x (trace x []) w).getD false
  have g : Consistent x (trace x []) (wires x) p := by
    intro w _ b h
    simp [p,h]
  exact ⟨_,(reachable _ _ v).mp (Joint.collect.mpr
    ⟨[],e,List.mem_map.mpr ⟨_,admits _ _ _ _ g,rfl⟩⟩)⟩

def consensus {α : Type} [DecidableEq α] (xs : List View) (q : View → Option α) :=
  match xs with
  | [] => none
  | y::ys => if ys.all (fun z => decide (q z=q y)) then q y else none

theorem common {α : Type} [DecidableEq α] (x) (q : View → Option α) (u)
    (v : Valid x) :
    consensus (worlds x) q=some u ↔ ∀ z,World x z → q z=some u := by
  obtain ⟨z,m⟩ := present _ v
  have e := (reachable _ _ v).mpr m
  simp only [←reachable _ _ v]
  cases r : worlds x with
  | nil => simp [r] at e
  | cons y ys =>
    simp only [consensus,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro a
      split at a
      · rename_i h
        intro b f
        rcases List.mem_cons.mp f with rfl|g
        · exact a
        exact (h _ g).trans a
      contradiction
    · intro a
      have c := a y (.head _)
      have p : ∀ b∈ys,q b=q y := fun b h => (a b (.tail _ h)).trans c.symm
      rw [if_pos p,c]

def read {α : Type} [DecidableEq α] (x : History) (q : View → Option α) :=
  if valid x then consensus (worlds x) q else none

theorem exactly {α : Type} [DecidableEq α] (x) (q : View → Option α) (u) :
    read x q=some u ↔ Valid x ∧ ∀ z,World x z → q z=some u := by
  unfold read
  split
  · rename_i h
    have e := (checked _).mp h
    exact (common x q u e).trans (and_iff_right e).symm
  · rename_i h
    simp [←checked,h]
end Dogma.Plural.External.Schedule
