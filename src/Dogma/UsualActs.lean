import Dogma.UsualShared
import Dogma.Distinct

set_option autoImplicit false
namespace Dogma.Usual.Shared
open Origin
theorem either {α β : Prop} : (¬α ∨ β) ↔ (α → β) := by
  constructor
  · exact fun h w => h.elim (fun n => False.elim (n w)) id
  · intro h
    by_cases u : α
    · exact .inr (h u)
    · exact .inl u

abbrev Id := Deal × Key



def compatible (act : KeyOf) (xs : List Case) :=
  (single xs).all fun x => (single xs).all fun y =>
    act x != act y || x.maker == y.maker

def OneActor (act : KeyOf) (xs : List Case) :=
  ∀ x ∈ single xs, ∀ y ∈ single xs, act x=act y → x.maker=y.maker

theorem compatible_iff (act xs) : compatible act xs=true ↔ OneActor act xs := by
  simp only [compatible,OneActor,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  apply forall_congr'; intro x
  apply forall_congr'; intro _
  apply forall_congr'; intro y
  apply forall_congr'; intro _
  exact either

def unique : List Id → List Id
  | [] => []
  | x::xs => if x ∈ xs then unique xs else x::unique xs

theorem member (n xs) : n ∈ unique xs ↔ n ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    unfold unique
    split
    · next h =>
      rw [ih,List.mem_cons]
      exact ⟨.inr,fun a => a.elim (fun e => e.symm ▸ h) id⟩
    · simp [ih]

theorem once (xs) : Many.Distinct (unique xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    unfold unique
    split
    · exact ih
    · next h => exact .cons (fun m => h ((member ..).mp m)) ih

def units (act : KeyOf) (xs : List Case) := unique ((single xs).map act)

theorem units_iff (act xs u) : u ∈ units act xs ↔
    ∃ x ∈ xs, x.fact.kind=.unilateral ∧ act x=u := by
  simp only [units,member,List.mem_map,single_iff,and_assoc]

inductive Measure where | anyDuty | allDuties
  deriving Repr, DecidableEq

def score (v : Measure) (act : KeyOf) (xs : List Case) (k : Id) :=
  match v with
  | .anyDuty => (single xs).any (fun x => act x == k && boundMaker x)
  | .allDuties => (single xs).all (fun x => act x != k || boundMaker x)

theorem any_iff (act xs k) : score .anyDuty act xs k=true ↔
    ∃ x ∈ single xs, act x=k ∧ x.maker=some x.debt.debtor := by
  simp [score,List.any_eq_true,boundMaker]

theorem all_iff (act xs k) : score .allDuties act xs k=true ↔
    ∀ x ∈ single xs, act x=k → x.maker=some x.debt.debtor := by
  simp only [score,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,boundMaker,beq_iff_eq]
  apply forall_congr'; intro _
  apply forall_congr'; intro _
  exact either

def majority {α : Type} (xs : List α) (p : α → Bool) :=
  if xs.isEmpty then none else some (greater xs p)

theorem majority_iff {α : Type} (xs : List α) p b :
    majority xs p=some b ↔ xs≠[] ∧ decide (xs.length<2*(xs.filter p).length)=b := by
  cases xs <;> simp [majority,List.isEmpty,greater,cardinal]

structure Report where
  links : Nat
  action : Option Evidence
  duties : Nat
  deals : Nat
  byDuty : Option Bool
  someDuty : Option Bool
  everyDuty : Option Bool
  deriving Repr, DecidableEq

def result (g act : KeyOf) (xs : List Case) : Report :=
  ⟨xs.length,answers g xs,(single xs).length,(units act xs).length,
   majority (single xs) boundMaker,majority (units act xs) (score .anyDuty act xs),
   majority (units act xs) (score .allDuties act xs)⟩

def read (v : Reading) (g act : KeyOf) (xs : List Case) :=
  if valid v xs && agrees g xs && compatible act xs then some (result g act xs) else none

theorem read_iff (v g act xs r) :
    read v g act xs=some r ↔ Admissible v xs ∧ (∃ p, Complete g xs p) ∧
      OneActor act xs ∧ result g act xs=r := by
  simp [read,valid_iff,possible,compatible_iff,and_assoc]

theorem both {v g act xs r} (h : read v g act xs=some r) (b y n m) :
    (endorses r.action b ∧ r.byDuty=some y ∧ r.someDuty=some n ∧ r.everyDuty=some m) ↔
    xs≠[] ∧ single xs≠[] ∧ units act xs≠[] ∧
      ∃ p, Complete g xs p ∧
        (∀ x ∈ single xs, p x=true ∧ self x=some (boundMaker x)) ∧
        greater xs p=b ∧ greater (single xs) boundMaker=y ∧
        greater (units act xs) (score .anyDuty act xs)=n ∧
        greater (units act xs) (score .allDuties act xs)=m := by
  obtain ⟨a,c,_,rfl⟩ := (read_iff ..).mp h
  have s := (agrees_iff ..).mp ((possible ..).mpr c)
  simp only [result,answers_iff s,majority_iff,←cardinal]
  constructor
  · rintro ⟨⟨i,p,f,d⟩,⟨j,e⟩,⟨k,l⟩,_,u⟩
    exact ⟨i,j,k,p,f,fun x w => ⟨f.1 x ((single_iff ..).mp w).1 _ (observed a w).1,
      known a x w⟩,d,e,l,u⟩
  · rintro ⟨i,j,k,p,f,_,d,e,l,u⟩
    exact ⟨⟨i,p,f,d⟩,⟨j,e⟩,⟨k,l⟩,k,u⟩

end Dogma.Usual.Shared
