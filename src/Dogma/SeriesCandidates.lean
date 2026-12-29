import Dogma.SeriesReadings
set_option autoImplicit false
namespace Dogma.Repeat.Common.Series
open Life Life.Ledger Mixed Revision Integrated

def fits (f : File) (x : Entry) (p : Path) :=
  ((picked f x).isNone || (picked f x)==some p) &&
    match p with
    | .refund => x.row.rights.refund
    | .repeatRegress => x.row.rights.regress
    | _ => false

def Available (f : File) (x : Entry) (p : Path) :=
  (∀ q, picked f x=some q → q=p) ∧
  (p=.refund ∧ x.row.rights.refund=true ∨ p=.repeatRegress ∧ x.row.rights.regress=true)

theorem fits_iff (f x p) : fits f x p=true ↔ Available f x p := by
  cases e : picked f x <;> cases p <;> simp [fits,Available,e]

def joint (f : File) (xs : List Entry) :=
  if xs.isEmpty then [] else
    [Path.refund,Path.repeatRegress].filter fun p => xs.all (fun x => fits f x p)

theorem joint_iff (f xs p) :
    p ∈ joint f xs ↔ xs≠[] ∧ ∀ x ∈ xs, Available f x p := by
  cases xs with
  | nil => simp [joint,List.isEmpty]
  | cons x xs =>
    simp only [joint,List.isEmpty,if_false,Bool.false_eq_true,List.mem_filter,List.all_eq_true,fits_iff]
    constructor
    · rintro ⟨_,allowed⟩
      exact ⟨nofun,allowed⟩
    rintro ⟨_,g⟩
    refine ⟨?_,g⟩
    rcases (g x (.head _)).2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp

theorem onePath (f xs) (h : Consistent f xs) (unit : f.unit=.together)
    (a b : Entry) (p : a ∈ xs) (q : b ∈ xs) (i j)
    (x : picked f a=some i) (y : picked f b=some j) : i=j := by
  rcases compare f xs h a b p q with rfl|l|r
  · exact Option.some.inj (x.symm.trans y)
  · exact l.2.2 unit i j x y
  exact (r.2.2 unit j i y x).symm

theorem known (f xs) (h : Consistent f xs) (a b : Entry)
    (p : a ∈ xs) (q : b ∈ xs)
    (beforePay : before a.history.e.second b.history.e.second=true)
    (x : a.row.facts.otherKnowledge=true) : b.row.facts.otherKnowledge=true := by
  rcases compare f xs h a b p q with rfl|l|r
  · exact x
  · exact l.2.1 x
  have rev := r.1
  simp only [before,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at rev beforePay
  simp only [Day] at rev beforePay
  omega

structure Version where
  course : List Entry
  available : List Path
  deriving Repr, DecidableEq

def versions (f : File) (hs : List History) :=
  (choices f hs).map fun xs => Version.mk xs (joint f xs)

theorem versions_iff (f hs u) :
    u ∈ versions f hs ↔
    u.course.map Entry.history=hs ∧ Consistent f u.course ∧
      u.available=joint f u.course := by
  simp only [versions,List.mem_map,choices_iff]
  constructor
  · rintro ⟨_,⟨x,h⟩,rfl⟩
    exact ⟨x,h,rfl⟩
  rintro ⟨x,h,j⟩
  exact ⟨u.course,⟨x,h⟩,by rw [←j]⟩

end Dogma.Repeat.Common.Series
