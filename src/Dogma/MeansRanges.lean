import Dogma.MeansDocket
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset





structure Range where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def Range.has (r : Range) (z : Nat) := r.lo ≤ z ∧ z ≤ r.hi

def unpaid (o d u : Nat) : Range := ⟨d-u,min d (o-u)⟩

theorem unpaid_iff (o d u z : Nat) (denied : d ≤ o) (paid : u ≤ o) :
    (unpaid o d u).has z ↔ Course o d u 0 z z := by
  simp only [unpaid,Range.has,←path_iff,path,decide_eq_true_eq]
  omega

def Flexible (v : Means.Reading) (r : Range) (a b n : Nat) :=
  ∃ x k, r.has x ∧ admissible ⟨a,b,k⟩=true ∧ access v x (union ⟨a,b,k⟩)=n

theorem byAmounts (v : Means.Reading) (r : Range) (a b n : Nat) :
    Flexible v r a b n ↔ ∃ x m, r.has x ∧ max a b ≤ m ∧ m ≤ a+b ∧ access v x m=n := by
  constructor
  · rintro ⟨x,k,h,g,rfl⟩
    have z := (all_unions a b _).mp ⟨k,g,rfl⟩
    exact ⟨x,_,h,z.1,z.2,rfl⟩
  · rintro ⟨x,m,h,low,high,k⟩
    obtain ⟨j,hj,rfl⟩ := (all_unions a b m).mpr ⟨low,high⟩
    exact ⟨x,j,h,hj,k⟩



structure Form where
  extraZero : Bool
  block : Range
  deriving Repr, DecidableEq

def Form.allows (r : Form) (z : Nat) :=
  (r.extraZero && z==0) || decide (r.block.lo ≤ z ∧ z ≤ r.block.hi)

def spectrum (v : Means.Reading) (r : Range) (a b : Nat) : Form :=
  match v with
  | .uncovered => ⟨false,⟨r.lo-(a+b),r.hi-max a b⟩⟩
  | .exhaust => ⟨false,if max a b = 0 then r else ⟨0,0⟩⟩
  | .complete => ⟨decide (r.lo ≤ a+b),⟨max r.lo (max a b + 1),r.hi⟩⟩

theorem spectrum_iff (v : Means.Reading) (r : Range) (a b n : Nat) (live : r.lo ≤ r.hi) :
    (spectrum v r a b).allows n=true ↔ Flexible v r a b n := by
  rw [byAmounts]
  cases v with
  | uncovered =>
    simp only [spectrum,Form.allows,access,Range.has,Bool.false_and,Bool.false_or,
      decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    constructor
    · intro h
      let x := max r.lo (n+max a b)
      by_cases nz : n=0
      · exact ⟨r.lo,a+b,by omega⟩
      · exact ⟨x,x-n,by dsimp [x];omega⟩
    · rintro ⟨x,m,_,_,_,_⟩;omega
  | exhaust =>
    simp only [spectrum,Form.allows,access,Range.has,Bool.false_and,Bool.false_or,
      decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    split
    · constructor
      · intro h;exact ⟨n,0,by simp <;> omega⟩
      · rintro ⟨x,m,_,_,_,k⟩;split at k <;> omega
    · dsimp only
      constructor
      · intro h;exact ⟨r.lo,max a b,by split <;> omega⟩
      · rintro ⟨x,m,_,_,_,k⟩;split at k <;> omega
  | complete =>
    simp only [spectrum,Form.allows,access,Range.has,Bool.false_and,Bool.false_or,
      decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    constructor
    · rintro (h|h)
      · exact ⟨r.lo,a+b,by split <;> omega⟩
      · exact ⟨n,max a b,by split <;> omega⟩
    · rintro ⟨x,m,_,_,_,k⟩;split at k <;> omega
end Dogma.Secondary.Means.Instant
