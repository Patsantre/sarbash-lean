import Dogma.NoticeBundleRun




set_option autoImplicit false
namespace Dogma.Repeat.Immediate.Bundle.Standard

abbrev Mark := Moment × Bool
def marks (t : Moment) (v : Trigger) : List Rated → List Mark
  | [] => []
  | y::ys => match act t y.original v with
    | none => marks t v ys
    | some a => (a.time,grade v y)::marks t v ys

theorem dated (t v ys m) : m ∈ marks t v ys ↔
    ∃ y ∈ ys, ∃ a, act t y.original v=some a ∧ m=(a.time,grade v y) := by
  induction ys with
  | nil => simp [marks]
  | cons y ys ih =>
    cases h : act t y.original v <;> simp [marks,h,ih,or_and_right,exists_or]

def latest : List Mark → Option Moment
  | [] => none
  | (_,false)::xs => latest xs
  | (a,true)::xs => match latest xs with
    | none => some a
    | some b => some (if a.through b then b else a)

def within (a : Moment) (b : Option Moment) := b.any (fun t => a.through t)

theorem last_iff (xs a) : within a (latest xs)=true ↔
    ∃ b, (b,true) ∈ xs ∧ a.through b=true := by
  induction xs with
  | nil => simp [within,latest,Option.any]
  | cons x xs ih =>
    rcases x with ⟨b,f⟩
    cases f
    · simp [latest,ih]
    have step : (∃ z, (z,true) ∈ (b,true)::xs ∧ a.through z=true) ↔
        a.through b=true ∨ ∃ z, (z,true) ∈ xs ∧ a.through z=true := by
      simp [or_and_right,exists_or]
    rw [step,←ih]
    simp only [latest]
    cases latest xs with
    | none => simp [within,Option.any]
    | some z =>
      simp only [within,Option.any]
      split <;> simp only [Moment.through_iff] at * <;> omega

def fitsAt (xs : List Mark) (limit : Option Moment) :=
  ∀ m ∈ xs, m.2=within m.1 limit

def consistentAt (xs : List Mark) :=
  xs.all fun m => m.2==within m.1 (latest xs)

theorem through_earlier (a b c : Moment) (ab : a.through b=true) (bc : b.through c=true) :
    a.through c=true := by
  simp only [Moment.through_iff] at *;omega

theorem monotone (xs d) (h : fitsAt xs d) {a b : Moment}
    (k : (a,false) ∈ xs) (p : (b,true) ∈ xs) : a.through b=false := by
  have g := h _ k
  have u := h _ p
  cases d with
  | none => contradiction
  | some t =>
    change false=a.through t at g
    change true=b.through t at u
    exact Bool.eq_false_iff.mpr fun e => Bool.false_ne_true (g.trans (through_earlier a b t e u.symm))

theorem possible (xs) : consistentAt xs=true ↔ ∃ bound, fitsAt xs bound := by
  simp only [consistentAt,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h;exact ⟨latest xs,h⟩
  · rintro ⟨d,h⟩ ⟨a,v⟩ k
    cases v with
    | false =>
      apply Eq.symm
      apply Bool.eq_false_iff.mpr
      intro w
      obtain ⟨b,p,e⟩ := (last_iff ..).mp w
      exact Bool.false_ne_true ((monotone xs d h k p).symm.trans e)
    | true =>
      exact ((last_iff ..).mpr ⟨a,k,by simp [Moment.through]⟩).symm

def same (s : Packet) (v : View) :=
  consistentAt (marks s.asOf .dispatch v.letters) &&
  consistentAt (marks s.asOf .delivery v.letters)

def assess (i x s r) :=
  (inquiry i x s r).map fun p => (p.1,p.2.1,p.2.2.filter (same s))

theorem scope (i x s r u e v) :
    (∃ ys, assess i x s r=.ok (u,e,ys) ∧ v ∈ ys) ↔
    Admits i x s u e ∧ Account e s r v ∧
    (∃ a, fitsAt (marks s.asOf .dispatch v.letters) a) ∧
    (∃ b, fitsAt (marks s.asOf .delivery v.letters) b) := by
  have out : (∃ ys, assess i x s r=.ok (u,e,ys) ∧ v ∈ ys) ↔
      ∃ xs, inquiry i x s r=.ok (u,e,xs) ∧ v ∈ xs ∧ same s v=true := by
    cases eq : inquiry i x s r with
    | error =>
      unfold assess
      simp [eq,Except.map]
    | ok a =>
      obtain ⟨w,o,ts⟩ := a
      unfold assess
      simp [eq,Except.map,List.mem_filter,and_assoc]
  rw [out]
  simp only [inquiry_iff,exactView,same,Bool.and_eq_true,possible]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,b,c⟩;exact ⟨a,(exactView ..).mp b,c⟩
  · rintro ⟨a,b,c⟩;exact ⟨_,⟨a,rfl⟩,(exactView ..).mpr b,c⟩
end Dogma.Repeat.Immediate.Bundle.Standard
