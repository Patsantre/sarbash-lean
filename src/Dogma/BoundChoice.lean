import Dogma.Election

set_option autoImplicit false
namespace Dogma

theorem Moment.inclusive {x y z : Moment} (a : x.through y = true)
    (b : y.through z = true) : x.through z = true := by
  simp only [Moment.through_iff] at *
  omega

namespace Alternative

theorem remains_fixed (v : View) (a : Case) (t u : Moment) (xs ys : List Event)
    (x : Event) (h : state v a t xs = some (.fixed x)) (later : t.through u = true)
    (ok : Trace.Admissible (xs ++ ys)) (dates : (xs++ys).all coherent=true) : state v a u (xs ++ ys) = some (.fixed x) := by
  obtain ⟨⟨ad,old,ord,_⟩,i,e,f⟩ := (fixed_iff _ _ _ _ _).mp h
  obtain ⟨l,k,b,d,w⟩ := e
  have same : Decisive v a u xs x := by
    refine ⟨i,⟨l,k,b,Moment.inclusive d later,w⟩,?_⟩
    intro y hy s
    by_cases n : y.time.through t = true
    · exact f y hy ⟨s.1,s.2.1,s.2.2.1,n,s.2.2.2.2⟩
    · simp only [Moment.through_iff] at d n ⊢
      omega
  exact (fixed_iff _ _ _ _ _).mpr ⟨⟨ad,Moment.inclusive old later,ok,dates⟩,
    (first_iff _ _ _ _ _ ok).mp (Many.persists _ _ _ _ ((first_iff _ _ _ _ _ ord).mpr same))⟩

theorem single (v : View) (a : Case) (t : Moment) (xs : List Event)
    (x y : Event) (h : Decisive v a t xs x) (g : Decisive v a t xs y)
    (ord : Trace.Admissible xs) : x = y := by
  exact Option.some.inj (((first_iff _ _ _ _ _ ord).mpr h).symm.trans
    ((first_iff _ _ _ _ _ ord).mpr g))




def satisfies (a : Case) (x : Event) (t : Moment) (y : Event) :=
  y.time.inside x.time t && y.what.debt == a.debt && y.what.actor == a.d &&
  y.what.act == x.what.act &&
  match y.what.way with
  | .conduct d => (owes a x.what.act).direct (delivery y d) && d.units == x.what.act.units
  | _ => false

def Performed (a : Case) (x : Event) (t : Moment) (y : Event) :=
  x.time.through y.time = true ∧ y.time.through t = true ∧ y.what.debt = a.debt ∧
  y.what.actor = a.d ∧ y.what.act = x.what.act ∧
  ∃ d, y.what.way = .conduct d ∧ Qualifies (owes a x.what.act) (delivery y d) ∧
    d.units = x.what.act.units

theorem satisfies_iff (a : Case) (x : Event) (t : Moment) (y : Event) :
    satisfies a x t y = true ↔ Performed a x t y := by
  unfold satisfies Performed
  cases y.what.way <;> simp [Moment.inside,direct_iff,and_assoc]

inductive Ask where | claim (b : Bond) | discharged | selectOne (who : Person)
  deriving Repr, DecidableEq

def result (v : View) (a : Case) (cut : Moment) (xs : List Event) : Option Ask :=
  match state v a cut xs with
  | none => none
  | some (.free p) => some (.selectOne p)
  | some (.fixed x) =>
    if xs.any (satisfies a x cut) then some .discharged else some (.claim (owes a x.what.act))

theorem claim_iff (v : View) (a : Case) (t : Moment) (xs : List Event) (b : Bond) :
    result v a t xs = some (.claim b) ↔ ∃ x, Well a t xs ∧ Decisive v a t xs x ∧
      (¬ ∃ y ∈ xs, Performed a x t y) ∧ owes a x.what.act = b := by
  have f : (∃ x, Well a t xs ∧ Decisive v a t xs x ∧
      (¬ ∃ y ∈ xs, Performed a x t y) ∧ owes a x.what.act = b) ↔
      ∃ x, state v a t xs = some (.fixed x) ∧
        (¬ xs.any (satisfies a x t) = true) ∧ owes a x.what.act = b := by
    simp only [fixed_iff,List.any_eq_true,satisfies_iff,and_assoc]
  rw [f]
  unfold result
  cases state v a t xs with
  | none => simp
  | some w =>
    cases w <;> simp
    split
    · next h =>
      obtain ⟨y,i,g⟩ := h
      simp; intro k; rw [k y i] at g; contradiction
    · next h => simp at h; simp; exact fun _ => h

theorem discharged_iff (v : View) (a : Case) (t : Moment) (xs : List Event) :
    result v a t xs = some .discharged ↔ ∃ x, state v a t xs = some (.fixed x) ∧
      ∃ y ∈ xs, Performed a x t y := by
  unfold result
  cases state v a t xs with
  | none => simp
  | some w => cases w <;> simp [List.any_eq_true,satisfies_iff]



def award (v : View) (a : Case) (t : Moment) (xs : List Event) (bs : List Bond) :=
  match result v a t xs with
  | some (.claim b) => bs == [b]
  | _ => false

theorem award_iff (v : View) (a : Case) (t : Moment) (xs : List Event) (bs : List Bond) :
    award v a t xs bs = true ↔ ∃ b, result v a t xs = some (.claim b) ∧ bs = [b] := by
  unfold award
  cases result v a t xs with
  | none => simp
  | some s => cases s <;> simp

theorem no_cumulative (v : View) (a : Case) (t : Moment) (xs : List Event) (b c : Bond)
    (ys : List Bond) : award v a t xs (b::c::ys) = false := by
  apply Bool.eq_false_iff.mpr
  simp [award_iff]

end Alternative
end Dogma
