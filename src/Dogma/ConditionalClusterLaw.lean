import Dogma.ConditionalCluster
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Conditions.Relation.Cluster



structure Result where
  cause : Option Cause
  target : Option Bond
  rest : List Bond
  available : Option Demand
  deriving Repr, DecidableEq

def Result.localRows (r : Result) := r.target.toList ++ r.rest
def Result.book (r : Result) (x : Layout) (d : Deal) := r.localRows ++ outside x d

def transform (x : Layout) (a : Term) (o : Option Cause) :=
  let keep := others x a.deal
  let p := x.target
  match o with
  | none => Result.mk none (if a.changed=Change.create then none else some p) keep none
  | some z =>
    let endAll := a.changed==Change.endDeal
    let one := if endAll || a.changed==Change.endRight then none
               else if a.changed==Change.alter then some {p with units:=x.revised} else some p
    ⟨some z,one,if endAll then [] else keep,if a.changed==Change.use then some p.answer else none⟩

def run (v : Source) (x : Layout) (a : Term) (w : Watch) :=
  if legal x a && Window.allowed v a && checked a w
  then some (transform x a (trigger a w)) else none

def Rule (x : Layout) (a : Term) (w : Watch) (r : Result) : Prop :=
  let rest := others x a.deal
  let b := x.target
  ((¬∃ z, Grounded a w z) ∧
    ((a.changed=Change.create ∧ r=⟨none,none,rest,none⟩) ∨
     (a.changed≠Change.create ∧ r=⟨none,some b,rest,none⟩))) ∨
  (∃ z, Grounded a w z ∧
    match a.changed with
    | .create => r=⟨some z,some b,rest,none⟩
    | .use => r=⟨some z,some b,rest,some b.answer⟩
    | .alter => r=⟨some z,some {b with units:=x.revised},rest,none⟩
    | .endRight => r=⟨some z,none,rest,none⟩
    | .endDeal => r=⟨some z,none,[],none⟩
    | .duty => False)

theorem run_iff (v x a w r) :
    run v x a w=some r ↔ Ready v x a w ∧ Rule x a w r := by
  unfold run
  split
  · rename_i y
    have h := (gate_iff ..).mp y
    have ne := h.1.2.2.2.2.2.2.1
    simp only [h, true_and,Rule,←pending_iff _ _ h.2.2,←trigger_iff a w _ h.2.2]
    cases trigger a w <;> cases k : a.changed <;>
      simp [transform,k] <;> first | exact eq_comm | exact False.elim (ne k)
  rename_i t
  simp [mt (gate_iff ..).mpr t]

theorem concrete (v x a w r) (h : run v x a w=some r) :
    Ready v x a w ∧ r=transform x a (trigger a w) := by
  have g := ((run_iff ..).mp h).1
  simp only [run,(gate_iff ..).mpr g,if_true,Option.some.injEq] at h
  exact ⟨g,h.symm⟩

theorem none_iff (v x a w) : run v x a w=none ↔ ¬Ready v x a w := by
  rw [←gate_iff]
  unfold run; split <;> simp_all

theorem pending (v x a w r) (h : run v x a w=some r)
    (z : ¬∃ t, Grounded a w t) (b) :
    b ∈ r.localRows ↔ b ∈ Cluster.localRows x a.deal := by
  obtain ⟨g,rfl⟩ := concrete _ _ _ _ _ h
  rw [described _ _ g.1]
  have t := (pending_iff _ _ g.2.2).mpr z
  by_cases e : a.changed=Change.create <;> simp [Result.localRows,t,transform,e,Joint.append]

theorem object (v x a w r) (h : run v x a w=some r) :
    ∀ b ∈ r.localRows, b.deal=a.deal := by
  obtain ⟨g,rfl⟩ := concrete _ _ _ _ _ h
  intro b m
  rw [Result.localRows,Joint.append] at m
  obtain p|p := m
  · have d := g.1.2.1
    cases k : a.changed <;> cases t : trigger a w <;> simp [transform,k,t] at p <;>
      subst b <;> exact d
  · have j : b ∈ others x a.deal := by
      cases k : a.changed <;> cases t : trigger a w <;> simp [transform,k,t] at p <;> exact p
    exact ((other_iff ..).mp j).2.1

theorem otherDeal (v x a w r) (h : run v x a w=some r) (b : Bond) (ne : b.deal≠a.deal) :
    b ∈ r.book x a.deal ↔ b ∈ x.opening := by
  have no : b ∉ r.localRows := fun m => ne (object _ _ _ _ _ h b m)
  simp [Result.book,Joint.append,no,outside,List.mem_filter,ne]

theorem otherRight (v x a w r) (h : run v x a w=some r) (b : Bond)
    (d : b.deal=a.deal) (k : b.key≠x.target.key) :
    b ∈ r.localRows ↔ b ∈ x.opening ∧ ¬(a.changed=Change.endDeal ∧ ∃ z, Grounded a w z) := by
  obtain ⟨g,rfl⟩ := concrete _ _ _ _ _ h
  have diff : b≠x.target := fun e => k (congrArg Bond.key e)
  have diff2 : b≠{x.target with units:=x.revised} := by
    intro e; have a := congrArg Bond.key e; exact k a
  simp only [←trigger_iff a w _ g.2.2]
  cases t : a.changed <;> cases trigger a w <;>
    simp [Result.localRows,transform,t,other_iff,k,d,diff,diff2,Joint.append]

theorem targetEnded (v x a w r) (h : run v x a w=some r)
    (t : a.changed=Change.endRight ∨ a.changed=Change.endDeal) :
    (x.target ∉ r.localRows ↔ ∃ z, Grounded a w z) := by
  obtain ⟨g,rfl⟩ := concrete _ _ _ _ _ h
  simp only [←trigger_iff a w _ g.2.2]
  rcases t with t|t <;> cases trigger a w <;>
    simp [Result.localRows,transform,t,other_iff,Joint.append]

theorem survives (v x a w r) (h : run v x a w=some r)
    (t : a.changed=Change.endRight ∨ a.changed=Change.endDeal) (m : ∃ z, Grounded a w z) :
    (∃ b, b ∈ r.localRows) ↔ a.changed=Change.endRight ∧
      ∃ b ∈ x.opening, b.deal=a.deal ∧ b.key≠x.target.key := by
  obtain ⟨g,rfl⟩ := concrete _ _ _ _ _ h
  obtain ⟨z,j⟩ := m
  have k := (trigger_iff _ _ _ g.2.2).mpr j
  rcases t with t|t <;> simp [Result.localRows,transform,t,k,other_iff]

def exercise (v : Source) (x : Layout) (a : Term) (w : Watch) (e : Item (Key × Demand)) :=
  (run v x a w).any fun r => r.cause.any fun z =>
    r.available==some e.what.2 && e.deal==a.deal && e.what.1==x.target.key &&
      e.time.inside z.time w.now

theorem exercise_iff (v x a w e) :
    exercise v x a w e=true ↔ Ready v x a w ∧ a.changed=Change.use ∧
    e.deal=a.deal ∧ e.what.1=x.target.key ∧
    Owes x.target e.what.2.against e.what.2.byWhom e.what.2.conduct
      e.what.2.object e.what.2.quantity ∧
    ∃ z, Grounded a w z ∧ z.time.through e.time=true ∧ e.time.through w.now=true := by
  simp only [←demand_iff,exact_request]
  unfold exercise run
  split
  · rename_i u
    have h := (gate_iff ..).mp u
    simp only [h,true_and,←trigger_iff a w _ h.2.2]
    cases k : a.changed <;> cases trigger a w <;>
      simp [transform,k,Option.any,Moment.inside,and_assoc,and_left_comm,and_comm]
  rename_i u
  simp [Option.any,mt (gate_iff ..).mpr u]

end Dogma.Conditions.Relation.Cluster
