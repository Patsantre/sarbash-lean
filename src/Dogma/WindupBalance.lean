import Dogma.WindupTrials



set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Dogma.Windup.Security
open Personal.End (Reading Demand count addressed timely)

def face (z : Coverage) := min z.book.obligation.units z.bond.cap

theorem size (z : Coverage) :
    absorbed z ≤ face z ∧
    face z - absorbed z = min z.bond.cap (atClose z.book).openAmount ∧
    (atClose z.book).credited + (atClose z.book).openAmount = z.book.obligation.units := by
  simp only [face,absorbed,atClose,balance,settle]
  omega

theorem repeatedCash (z : Coverage) (xs : List Nat)
    (paid : xs.foldr (fun a b => a+b) 0=(atClose z.book).credited) :
    (Personal.Cash.series ⟨face z,z.book.obligation.units-face z⟩ xs).secured =
      face z-absorbed z := by
  rw [Personal.Cash.cumulative,paid,(Personal.Cash.payment _ _).1]
  have s := size z
  simp only [face] at s ⊢
  omega

def usable (v : Reading) (z : Coverage) (d : Personal.End.Demand) (c s : Moment) :=
  link z && (writeOff z.book .debtor c s .yes).isSome &&
    addressed z.bond d && timely v z.book.entry.when d

theorem selected (v : Reading) (z : Coverage) (d : Personal.End.Demand) (c s : Moment) (j : Nat) :
    protectedUnit v z [d] c s j=true ↔
    usable v z d c s=true ∧ max (absorbed z) d.lo≤j ∧ j<min (face z) d.hi := by
  simp only [protectedUnit,Personal.End.keeps,Personal.End.matchesUnit,usable,eligible,face,
     List.any_eq_true,List.mem_cons,List.not_mem_nil,or_false,exists_eq_left,Bool.and_eq_true,Bool.or_eq_true,
     false_or,true_and,decide_eq_true_eq]
  simp
  constructor
  · rintro ⟨A,⟨b,m,n⟩,⟨⟨u,y⟩,w⟩,i⟩
    exact ⟨⟨⟨A,u⟩,y⟩,by omega,by omega⟩
  · rintro ⟨⟨⟨A,u⟩,y⟩,b,i⟩
    exact ⟨A,⟨by omega,by omega,by omega⟩,⟨⟨u,y⟩,by omega⟩,by omega⟩

theorem countSegment (l h n : Nat) :
    count (fun j => decide (l≤j ∧ j<h)) n=min n h-l := by
  induction n with
  | zero => simp [count]
  | succ n m =>
    simp only [count,m,decide_eq_true_eq]
    split <;> omega

theorem oneDemand (v : Reading) (z : Coverage) (d : Personal.End.Demand) (c s : Moment) :
    covered v z [d] c s =
      if usable v z d c s then min (face z) d.hi-max (absorbed z) d.lo else 0 := by
  let hi := if usable v z d c s then min (face z) d.hi else 0
  have eq : protectedUnit v z [d] c s =
      (fun j => decide (max (absorbed z) d.lo≤j ∧ j<hi)) := by
    funext j
    rw [Bool.eq_iff_iff,selected,decide_eq_true_eq]
    cases w : usable v z d c s <;> simp [hi,w]
  rw [covered,eq,countSegment]
  dsimp only [hi,face]
  split <;> omega

theorem whole (v : Reading) (z : Coverage) (d : Personal.End.Demand) (c s : Moment)
    (ok : usable v z d c s=true) (first : d.lo=0) (all : face z≤d.hi) :
    covered v z [d] c s=min z.bond.cap (atClose z.book).openAmount := by
  rw [oneDemand,ok,if_pos rfl,first,Nat.max_zero,Nat.min_eq_left all]
  exact (size z).2.1


theorem reindex (v : Reading) (z : Coverage) (d : Personal.End.Demand) (c s : Moment) (k : Nat)
    (ok : usable v z d c s=true) (first : d.lo=absorbed z) (part : d.hi=d.lo+k) :
    covered v z [d] c s=min k (min z.bond.cap (atClose z.book).openAmount) := by
  rw [oneDemand,ok,if_pos rfl,part,first,← (size z).2.1]
  omega

end Dogma.Windup.Security
