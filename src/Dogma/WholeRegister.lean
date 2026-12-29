import Dogma.WholeTests
set_option autoImplicit false
namespace Dogma.Whole.Register



structure File where
  changes : PartyChange
  originals : List Bond
  completeness : Evidence

def agrees (q : File) (xs : List Bond) :=
  q.completeness == .yes && Many.distinct (q.originals.map Bond.key) &&
  q.originals.all (fun b => b.basis == .agreement && decide (0 < b.units) && decide (b ∈ xs)) &&
  xs.all (fun b => decide (b ∈ q.originals))

def review (q : File) (xs : List Bond) (done : List Done) :=
  if agrees q xs then position q.changes xs done else none

theorem account (q xs done ys) :
    review q xs done = some ys ↔
      q.completeness = .yes ∧ Many.Distinct (q.originals.map Bond.key) ∧
      (∀ b ∈ q.originals, b.basis = .agreement ∧ 0 < b.units ∧ b ∈ xs) ∧
      (∀ b ∈ xs, b ∈ q.originals) ∧ Complete q.changes xs done ∧
      xs.map (next q.changes) = ys := by
  have part (p : Bool) (o : Option (List Bond)) : (if p then o else none) = some ys ↔
      p = true ∧ o = some ys := by cases p <;> simp
  simp only [review,position,part,full_iff,Option.some.injEq]
  simp [agrees,Many.distinct_iff,List.all_eq_true,and_assoc]

theorem authentic (q xs done ys b) (ok : review q xs done = some ys) (h : b ∈ xs) :
    b ∈ q.originals ∧ b.basis = .agreement ∧ 0 < b.units := by
  obtain ⟨_,_,a,c,_⟩ := (account ..).mp ok
  exact ⟨c _ h,(a _ (c _ h)).1,(a _ (c _ h)).2.1⟩

open Tests
def q : File := ⟨change,[p,w],.yes⟩
def harm := {w with basis:=.injury,source:=100}
def proposed (s : File) (a : Bond) := review s [p,a] [dp,{dw with source:=a}]

theorem provenance :
    (position change [p,harm] [dp,{dw with source:=harm}]).isSome = true ∧
    proposed q harm = none ∧ proposed q {w with basis:=.injury} = none ∧
    proposed q {w with source:=100} = none ∧
    proposed {q with originals:=[p,harm]} harm = none ∧
    proposed {q with originals:=[p,w,w]} w = none ∧
    proposed {q with originals:=[p,w,{p with key:=23}]} w = none ∧
    proposed {q with completeness:=.unknown} w = none ∧
    (proposed {q with originals:=[w,p]} w).isSome = true ∧
    (proposed {q with originals:=[p,{w with source:=11}]} {w with source:=11}).isSome = true := by
  repeat' first | apply And.intro | rfl
end Dogma.Whole.Register
