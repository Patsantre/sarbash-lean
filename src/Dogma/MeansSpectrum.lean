import Dogma.MeansRanges
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset



def Form.cap (r : Form) (bound : Nat) : Form :=
  {r with block:=
    if r.block.lo ≤ r.block.hi then ⟨min bound r.block.lo,min bound r.block.hi⟩
    else r.block}

theorem cap_iff (r : Form) (bound z : Nat) :
    (r.cap bound).allows z=true ↔ ∃ n, r.allows n=true ∧ min bound n=z := by
  simp only [Form.cap,Form.allows,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq]
  split
  · dsimp only
    constructor
    · rintro (⟨h,rfl⟩|k)
      · exact ⟨0,Or.inl ⟨h,rfl⟩,by simp⟩
      · exact ⟨max r.block.lo z,Or.inr (by omega),by omega⟩
    · rintro ⟨n,(⟨h,rfl⟩|k),rfl⟩
      · exact Or.inl ⟨h,by simp⟩
      · exact Or.inr (by omega)
  · constructor
    · rintro (⟨h,rfl⟩|k)
      · exact ⟨0,Or.inl ⟨h,rfl⟩,by simp⟩
      · omega
    · rintro ⟨n,(⟨h,rfl⟩|k),rfl⟩
      · exact Or.inl ⟨h,by simp⟩
      · omega

def amounts (v : Means.Reading) (o d u a b limit : Nat) :=
  (spectrum v (unpaid o d u) a b).cap limit

theorem amounts_iff (v : Means.Reading) (o d u a b limit z : Nat)
    (denied : d ≤ o) (paid : u ≤ o) :
    (amounts v o d u a b limit).allows z=true ↔
    ∃ x k, Course o d u 0 x x ∧ admissible ⟨a,b,k⟩=true ∧
      min limit (access v x (union ⟨a,b,k⟩))=z := by
  unfold amounts
  rw [cap_iff]
  have live : (unpaid o d u).lo ≤ (unpaid o d u).hi := by simp only [unpaid];omega
  constructor
  · rintro ⟨n,j,rfl⟩
    obtain ⟨x,k,h,a,rfl⟩ := (spectrum_iff v _ a b n live).mp j
    exact ⟨x,k,(unpaid_iff _ _ _ _ denied paid).mp h,a,rfl⟩
  · rintro ⟨x,k,h,g,rfl⟩
    exact ⟨_,(spectrum_iff v (unpaid o d u) a b _ live).mpr
      ⟨x,k,(unpaid_iff _ _ _ _ denied paid).mpr h,g,rfl⟩,rfl⟩

theorem notSpent (v : Means.Reading) (o d u a b limit z : Nat)
    (denied : d ≤ o) (paid : u ≤ o) (h : (amounts v o d u a b limit).allows z=true) :
    z+u ≤ o ∧ z ≤ d ∧ z ≤ limit := by
  obtain ⟨x,k,c,_,rfl⟩ := (amounts_iff v o d u a b limit z denied paid).mp h
  have l := same _ _ _ _ _ _ c
  cases v <;> simp only [access] <;> (try split) <;> omega

theorem allCovered (v : Means.Reading) (o d u a b limit z : Nat)
    (denied : d ≤ o) (paid : u ≤ o)
    (covers : min d (o-u) ≤ max a b)
    (h : (amounts v o d u a b limit).allows z=true) : z=0 := by
  obtain ⟨x,k,c,w,rfl⟩ := (amounts_iff v o d u a b limit z denied paid).mp h
  have l := same _ _ _ _ _ _ c
  have g := (all_unions a b _).mp ⟨k,w,rfl⟩
  rw [(endpoints v x _).2.1 (by omega)]
  simp

theorem noMeans (v : Means.Reading) (o d limit z : Nat) (h : d ≤ o) :
    (amounts v o d 0 0 0 limit).allows z=true ↔ min limit d=z := by
  rw [amounts_iff v _ _ _ _ _ _ _ h (Nat.zero_le _)]
  constructor
  · rintro ⟨x,k,c,_,rfl⟩
    have e : d=x := by have := same _ _ _ _ _ _ c;omega
    simp [union,(endpoints v x 0).1,e]
  · intro e
    exact ⟨d,0,by simp [←path_iff,path,h],by decide,by simp [union,(endpoints v d 0).1,e]⟩
end Dogma.Secondary.Means.Instant
