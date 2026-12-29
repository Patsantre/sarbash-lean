import Dogma.Plural


set_option autoImplicit false
namespace Dogma.Plural.Named

variable {α : Type}

def byName (p : Person) : List (Person × α) → Option α
  | [] => none
  | (q,x)::xs => if p = q then some x else byName p xs

theorem byName_iff (p : Person) (rows : List (Person × α)) (x : α)
    (ok : Many.Distinct (rows.map Prod.fst)) :
    byName p rows = some x ↔ (p,x) ∈ rows := by
  induction rows with
  | nil => simp [byName]
  | cons y rows ih =>
    obtain ⟨q,v⟩ := y
    cases ok with
    | cons fresh tail =>
      by_cases h : p = q
      · subst q
        have out : (p,x) ∉ rows := fun m => fresh (List.mem_map.mpr ⟨(p,x),m,rfl⟩)
        simp [byName,out]; exact eq_comm
      · simp [byName,h,ih tail]

def gather (rows : List (Person × α)) : List Person → Option (List (Person × α))
  | [] => some []
  | p::ps => do
    let x ← byName p rows
    let rest ← gather rows ps
    return (p,x)::rest

theorem gather_iff (rows : List (Person × α)) (ps : List Person) (ys : List (Person × α))
    (ok : Many.Distinct (rows.map Prod.fst)) :
    gather rows ps = some ys ↔ ys.map Prod.fst = ps ∧ ∀ y ∈ ys, y ∈ rows := by
  induction ps generalizing ys with
  | nil => cases ys <;> simp [gather]
  | cons p ps ih =>
    cases ys with
    | nil => simp [gather,bind,Option.bind_eq_some]
    | cons y ys =>
      obtain ⟨q,v⟩ := y
      by_cases h : q = p
      · subst q
        simp [gather,bind,Option.bind_eq_some,byName_iff p rows _ ok,ih]
        simp [and_left_comm,and_assoc,and_comm]
      · simp [gather,bind,Option.bind_eq_some,h,Ne.symm h]

def arrange (ps : List Person) (rows : List (Person × α)) :=
  if Many.distinct ps && Many.distinct (rows.map Prod.fst) &&
     rows.all (fun r => decide (r.1 ∈ ps)) then gather rows ps else none

def Same (ps : List Person) (rows ys : List (Person × α)) :=
  Many.Distinct ps ∧ Many.Distinct (rows.map Prod.fst) ∧
  (∀ r ∈ rows, r.1 ∈ ps) ∧ ys.map Prod.fst = ps ∧ ∀ y ∈ ys, y ∈ rows

theorem arrange_iff (ps : List Person) (rows ys : List (Person × α)) :
    arrange ps rows = some ys ↔ Same ps rows ys := by
  unfold arrange Same
  by_cases h : Many.Distinct (rows.map Prod.fst)
  · split
    · next g =>
      simp [Many.distinct_iff,List.all_eq_true] at g
      simp [g.1.1,h,gather_iff rows ps ys h]; exact fun _ _ => g.2
    · next g =>
      simp [Many.distinct_iff,List.all_eq_true,h] at g
      simp [h]
      intro a b
      obtain ⟨x,r,e⟩ := g a
      exact (e (b x r)).elim
  · simp [Many.distinct_iff,h]

theorem unchanged (ps : List Person) (xs ys : List (Person × α))
    (hx : Many.Distinct (xs.map Prod.fst)) (hy : Many.Distinct (ys.map Prod.fst))
    (same : ∀ r, r ∈ xs ↔ r ∈ ys) : arrange ps xs = arrange ps ys := by
  have h (z : List (Person × α)) : arrange ps xs = some z ↔ arrange ps ys = some z := by
    simp only [arrange_iff,Same,hx,hy,same]
  cases a : arrange ps xs with
  | some zs => exact ((h _).mp a).symm
  | none =>
    cases b : arrange ps ys with
    | none => rfl
    | some zs => exact a.symm.trans ((h _).mpr b)

end Dogma.Plural.Named
