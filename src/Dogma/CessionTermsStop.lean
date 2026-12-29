import Dogma.CessionTermsAtExercise



set_option autoImplicit false
namespace Dogma.Cession.TermsAt.Stop
variable {α : Type}

structure Term (α : Type) where
  value : α
  untilExcl : Option Moment
  deriving DecidableEq, Repr

def save (x : Clause α) : Clause (Term α) :=
  ⟨x.subject,x.holder,x.starts,x.stops,⟨x.value,x.stops⟩⟩

def tryAt (test : α → Moment → Bool) (y : Term α) (t : Moment) :=
  y.untilExcl.any (·.through t) || test y.value t

def transfer (f : File) (xs : List (Clause α)) (r : Rules) :=
  decideAt f (contents f.move.old (xs.map save)) r

def inspect (f : File) (xs : List (Clause α)) (r : Rules)
    (test : α → Moment → Bool) (t : Moment) (d : Demand) :=
  (transfer f xs r).map (exercise (tryAt test) t d)

def Effective (x : Clause α) (t : Moment) :=
  ∀ u, x.stops = some u → t.earlier u = true

theorem check_iff (test : α → Moment → Bool) (x : Clause α) (t : Moment) :
    tryAt test (save x).value t = true ↔ (Effective x t → test x.value t = true) := by
  cases e : x.stops with
  | none => simp [tryAt,save,Effective,e,Option.any]
  | some u =>
    by_cases h : u.through t = true
    · have a : t.earlier u = false := by
        rw [← Bool.not_eq_true,Moment.before_iff]
        rw [Moment.through_iff] at h
        omega
      simp [tryAt,save,Effective,e,Option.any,h,a]
    · have a : t.earlier u = true := by
        rw [Moment.before_iff]
        rw [Moment.through_iff] at h
        omega
      simp [tryAt,save,Effective,e,Option.any,h,a]

theorem stored (f : File) (xs : List (Clause α)) (r a) (ok : transfer f xs r = some a) (y) :
    y ∈ a.terms.other ↔ ∃ x ∈ xs, Applies f.move.old (identify f.initial) f.move.date x ∧
      y = Term.mk x.value x.stops := by
  rw [(inventory ok).1,List.mem_map]
  constructor
  · rintro ⟨z,m,rfl⟩
    obtain ⟨w,k,b,rfl⟩ := (deliver_iff ..).mp m
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp k
    exact ⟨x,p,b,rfl⟩
  · rintro ⟨x,p,b,rfl⟩
    exact ⟨_,(deliver_iff ..).mpr ⟨save x,List.mem_map.mpr ⟨x,p,rfl⟩,b,rfl⟩,rfl⟩

def Allowed (f : File) (xs : List (Clause α)) (a : Report (List (Term α)))
    (test : α → Moment → Bool) (t : Moment) (d : Demand) :=
  d.byWhom = f.move.next ∧
  a.prior.current.b.matches {d with byWhom := f.move.old} = true ∧
  f.move.date.through t = true ∧ f.initial.terms.due.through t = true ∧
  ∀ y ∈ xs, Applies f.move.old (identify f.initial) f.move.date y →
    Effective y t → test y.value t = true

theorem use_iff (f : File) (xs : List (Clause α)) (r a) (ok : transfer f xs r = some a)
    (test t d) :
    exercise (tryAt test) t d a = true ↔ Allowed f xs a test t d := by
  rw [exercise_iff ok,Allowed]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · intro h y m g
    exact (check_iff ..).mp (h (save y) (List.mem_map.mpr ⟨y,m,rfl⟩) g)
  · intro h z m g
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
    exact (check_iff ..).mpr (h y k g)

theorem inspect_iff (f : File) (xs : List (Clause α)) (r test t d) :
    inspect f xs r test t d = some true ↔
      r.law = .no ∧ r.contract = .no ∧ ∃ a,
        Text f (contents f.move.old (xs.map save)) a ∧ Allowed f xs a test t d := by
  unfold inspect
  constructor
  · intro h
    cases u : transfer f xs r with
    | none => rw [u] at h; contradiction
    | some a =>
      simp only [u,Option.map,Option.some.injEq] at h
      obtain ⟨l,c,g⟩ := (decide_iff ..).mp u
      exact ⟨l,c,a,g,(use_iff f xs r a u test t d).mp h⟩
  · rintro ⟨l,c,a,g,k⟩
    have u : transfer f xs r = some a := (decide_iff ..).mpr ⟨l,c,g⟩
    simp only [u,Option.map,Option.some.injEq]
    exact (use_iff f xs r a u test t d).mpr k



theorem still (f : File) (xs : List (Clause α)) (r a b)
    (old : decideAt f (contents f.move.old xs) r = some a)
    (ok : transfer f xs r = some b) (test t d)
    (live : ∀ y ∈ xs, Applies f.move.old (identify f.initial) f.move.date y → Effective y t) :
    exercise (tryAt test) t d b = exercise test t d a := by
  have p := (sameTerms old).1
  have z := (sameTerms ok).1
  have eq := (Prod.mk.inj (Option.some.inj (z.symm.trans p))).1
  rw [Bool.eq_iff_iff,use_iff f xs r b ok,exercise_iff old,Allowed,eq]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  exact ⟨fun h y m g => h y m g (live y m g),fun h y m g _ => h y m g⟩

end Dogma.Cession.TermsAt.Stop
