import Dogma.BargainExclusive






set_option autoImplicit false
namespace Dogma.Injury.Selection.Forecast.Bargain




def Both (p d c b : Nat) : Prop :=
  ∃ n, Samples.claim p d .penalty=[(.exclusive,n)] ∧
    Samples.claim p d .damages=[] ∧ d ≤ n+c ∧ n ≤ d+b

theorem compared (p d c b) : Both p d c b ↔ d ≤ p+c ∧ p ≤ d+b := by
  simp [Both,(priced p d).1,(priced p d).2]

def Stable (lo hi p c b : Nat) :=
  lo ≤ hi ∧ 0 < p ∧ ∀ d, lo ≤ d → d ≤ hi → Both p d c b

theorem worst (lo hi p c b) :
    Stable lo hi p c b ↔ lo ≤ hi ∧ 0 < p ∧ hi ≤ p+c ∧ p ≤ lo+b := by
  simp only [Stable,compared]
  constructor
  · rintro ⟨le,pos,h⟩
    exact ⟨le,pos,(h hi le (Nat.le_refl _)).1,(h lo (Nat.le_refl _) le).2⟩
  · rintro ⟨h,k,l,m⟩
    exact ⟨h,k,fun _ _ _ => ⟨by omega,by omega⟩⟩

def suggest (lo hi c b : Nat) : Option (Nat × Nat) :=
  let first := max 1 (hi-c)
  let last := lo+b
  if lo ≤ hi ∧ first ≤ last then some (first,last) else none

theorem choices (lo hi p c b) : Stable lo hi p c b ↔
    ∃ low high, suggest lo hi c b=some (low,high) ∧ low ≤ p ∧ p ≤ high := by
  rw [worst]
  simp only [suggest]
  split
  · constructor
    · intro s
      exact ⟨_,_,rfl,by omega⟩
    · rintro ⟨_,_,w,h⟩
      have e := Option.some.inj w
      rw [Prod.mk.injEq] at e
      omega
  · simp
    omega

theorem width (lo hi c b) :
    (∃ p, Stable lo hi p c b) ↔ lo ≤ hi ∧ 0 < lo+b ∧ hi-lo ≤ c+b := by
  simp only [worst]
  constructor
  · rintro ⟨p,h⟩
    omega
  · intro h
    exact ⟨lo+b,by omega⟩

theorem symmetric (lo hi p e) :
    Stable lo hi p e e ↔ 0 < p ∧ Accurate lo hi p e := by
  simp only [worst,←allOutcomes,fits,decide_eq_true_eq]
  omega

theorem payment (lo hi p c b d ps) (stable : Stable lo hi p c b)
    (l : lo ≤ d) (u : d ≤ hi)
    (ord : Trace.ordered ps=true) (ids : EventKeys.disjoint [letter .penalty] ps=true)
    (noLoss : (read Trials.t (bonds p d) (letter .penalty).time ps).2=0)
    (notOver : (read Trials.t (bonds p d) (letter .penalty).time ps).1 ≤ p) :
    let got := (read Trials.t (bonds p d) (letter .penalty).time ps).1
    ∃ left, request p d .penalty ps=[(.exclusive,left)] ∧ request p d .damages ps=[] ∧
      got+left=p ∧ d ≤ got+left+c ∧ got+left ≤ d+b := by
  have h := (compared ..).mp (stable.2.2 d l u)
  simp [amount,ord,ids,noLoss]
  omega

theorem onePrice (p) : Stable 6 10 p 3 1 ↔ p=7 := by rw [worst];omega

theorem costs :
    suggest 6 10 3 1=some (7,7) ∧ suggest 6 10 2 2=some (8,8) ∧
    suggest 6 11 3 1=none ∧ suggest 8 8 0 0=some (8,8) ∧ suggest 0 0 0 0=none ∧
    suggest 10 6 3 1=none ∧ suggest 6 10 4 2=some (6,8) ∧
    ¬ Both 8 6 3 1 ∧ Both 8 8 0 0 := by
  simp only [compared]
  decide

theorem timing :
    (∀ d : Nat, 6 ≤ d → d ≤ 10 → ∃ p, 0 < p ∧ Both p d 0 0) ∧
    ¬(∃ p, Stable 6 10 p 0 0) := by
  constructor
  · intro d l _
    exact ⟨d,by omega,(compared ..).mpr (by omega)⟩
  · rw [width]
    decide

end Dogma.Injury.Selection.Forecast.Bargain
