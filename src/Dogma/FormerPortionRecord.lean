import Dogma.FormerPortionLedger
set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate.Period.Portions


def bare (x : Edit) : Edit := ⟨{x.row with letter:=none},x.firstDay,none⟩

def visible (a : Agreement) (xs : List Edit) :=
  (shown (book a) xs).map bare

def regular (f : Record) : Nat → List Edit → Bool
  | _,[] => true
  | n,x::xs => check f n x && regular f x.row.version.day xs

def principal (a : Agreement) (xs : List Edit) : Option Text :=
  let f := book a
  let masked := visible a xs
  if startOK f masked && regular f a.loan.first.day masked then
    some (latest f.original masked)
  else none

def joint (a xs) := (principal a xs,answers a xs)

def Registered (f : Record) : Nat → List Edit → Prop
  | _,[] => True
  | n,x::xs =>
    x.row.link = f.loan.link ∧ n < x.row.version.day ∧ x.row.version.day ≤ f.loan.cut ∧
    x.row.version.day ≤ x.row.version.price.due ∧ 0 < x.row.version.price.principal ∧
    x.row.version.day ≤ x.firstDay ∧ x.firstDay ≤ x.row.version.price.due ∧
    x.row.version.price.due-x.firstDay ≤ 10 ∧ Registered f x.row.version.day xs

theorem regular_iff (f n xs) :
    regular f n (xs.map bare)=true ↔ Registered f n xs := by
  induction xs generalizing n with
  | nil => simp [regular,Registered]
  | cons x xs ih =>
    simp only [List.map,regular,Bool.and_eq_true,check_iff,ih,Registered]
    simp [Valid,bare,and_assoc]

theorem maskedKeys (xs : List Edit) :
    keys ((xs.map bare).map Edit.row) = keys (xs.map Edit.row) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.row.version.key :: keys ((xs.map bare).map Edit.row) = x.row.version.key :: keys (xs.map Edit.row)
    rw [ih]

theorem maskedLatest (s xs) : latest s (xs.map bare) = latest s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x _ ih => exact ih x.text

theorem principal_iff (a xs t) :
    principal a xs=some t ↔ startOK (book a) (shown (book a) xs)=true ∧
      Registered (book a) a.loan.first.day (shown (book a) xs) ∧
      t=latest (book a).original (shown (book a) xs) := by
  simp only [principal,visible,startOK,maskedKeys,maskedLatest]
  split
  · next h =>
    rw [Bool.and_eq_true,regular_iff] at h
    simp [h,eq_comm]
  · next h =>
    rw [Bool.and_eq_true,regular_iff] at h
    constructor
    · intro p; cases p
    · exact fun p => False.elim (h ⟨p.1,p.2.1⟩)

theorem independent (a xs ys) (same : visible a xs=visible a ys) :
    (joint a xs).1 = (joint a ys).1 := by simp only [joint,principal,same]

theorem documents (a n s xs z) (h : Path a n s xs z) :
    Registered (book a) n xs := by
  induction h with
  | done => trivial
  | next k _ _ _ ih =>
    obtain ⟨⟨i,j,d,r,p,_⟩,t,b,c,_⟩ := (check_iff ..).mp k
    exact ⟨i,j,d,r,p,t,b,c,ih⟩

theorem coherent (a xs z) (w : z ∈ (joint a xs).2) :
    (joint a xs).1 = some z.debt := by
  have ok : startOK (book a) (shown (book a) xs)=true := by
    simp only [joint,answers] at w
    split at w
    · assumption
    · simp at w
  exact (principal_iff ..).mpr
    ⟨ok,documents _ _ _ _ _ ((answers_iff ..).mp w).2.2.2.2,(limits a xs z w).1⟩

theorem noLetters (a n s xs) : Registered (book a) n xs →
    ∃ z, Path a n s (xs.map bare) z := by
  induction xs generalizing n s with
  | nil => exact fun _ => ⟨s,.done _ _⟩
  | cons x xs ih =>
    intro h
    have e := (regular_iff ..).mpr h
    rw [List.map,regular,Bool.and_eq_true,regular_iff] at e
    obtain ⟨z,w⟩ := ih _ (step a s (bare x) false) e.2
    exact ⟨z,.next e.1 (.inl ⟨rfl,rfl⟩) ((step_iff ..).mp rfl) w⟩

theorem allowed (a xs t) (silent : visible a xs = shown (book a) xs) :
    principal a xs=some t ↔ ∃ z ∈ answers a xs, z.debt=t := by
  constructor
  · intro k
    obtain ⟨b,d,rfl⟩ := (principal_iff ..).mp k
    obtain ⟨z,w⟩ := noLetters a _ (initial a) _ d
    change Path a a.loan.first.day (initial a) (visible a xs) z at w
    rw [silent] at w
    have u : z ∈ answers a xs := by simp only [answers,b,if_true,follow_iff]; exact w
    exact ⟨z,u,(limits a xs z u).1⟩
  rintro ⟨z,w,rfl⟩
  exact coherent a xs z w

end Dogma.Personal.Amend.FormerRate.Period.Portions
