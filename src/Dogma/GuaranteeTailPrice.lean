import Dogma.GuaranteeUnbounded
import Dogma.GuaranteeDetermine
set_option autoImplicit false
namespace Dogma.Guarantee.Settlement.Tail



def locate (z : Nat → Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if z (n+1)=z 0 then locate z n else some (n+1)

theorem constant (z m) :
    locate z m=none ↔ ∀ x, x≤m → z x=z 0 := by
  induction m with
  | zero =>
    simp only [locate]
    exact ⟨fun _ x h => by rw [Nat.eq_zero_of_le_zero h],fun _ => True.intro⟩
  | succ n ih =>
    rw [locate]
    split
    · rename_i e
      rw [ih]
      constructor
      · intro h x t
        by_cases a : x=n+1
        · exact a.symm ▸ e
        exact h x (by omega)
      · exact fun h x l => h x (Nat.le_step l)
    · rename_i e
      exact iff_of_false (by simp) (fun g => e (g _ (Nat.le_refl _)))

theorem changed (z m x) (t : locate z m=some x) :
    0<x ∧ x≤m ∧ z x≠z 0 := by
  induction m with
  | zero => cases t
  | succ n ih =>
    rw [locate] at t
    split at t
    · obtain ⟨l,h,r⟩ := ih t
      exact ⟨l,Nat.le_step h,r⟩
    · cases t
      exact ⟨by omega,Nat.le_refl _,by assumption⟩

def counter (f d q) := locate (trial f d q) ((ramp f d q).start+1)

theorem iffConstant (f d q) :
    counter f d q=none ↔ ∀ x, trial f d q x=trial f d q 0 := by
  rw [counter,constant]
  constructor
  · intro h x
    let a := (ramp f d q).start
    have k : trial f d q (a+1)=trial f d q a :=
      (h _ (Nat.le_refl _)).trans (h a (Nat.le_succ _)).symm
    by_cases e : x≤a+1
    · exact h x e
    exact (flat (stable f d q) k x (show a≤x by omega)).trans
      (h a (Nat.le_succ _))
  · exact fun u x _ => u x

def answer (f : Feed) (d : Nat) (k : Key) (q : Price) : Samples.Answer :=
  if accepts f d k q then
    match counter f d q with
    | none => .unique (trial f d q 0)
    | some _ => .different
  else .outside

theorem price (f d k q n) :
    answer f d k q=.unique n ↔ One f d k q ∧ Determined f d q n := by
  rw [←domain]
  constructor
  · intro h
    unfold answer at h
    split at h
    · rename_i good
      cases e : counter f d q with
      | none =>
        rw [e] at h
        change Samples.Answer.unique (trial f d q 0)=.unique n at h
        cases h
        exact ⟨good,fun u => (key f d k q u good).trans ((iffConstant ..).mp e (u k))⟩
      | some x => rw [e] at h; cases h
    · contradiction
  · rintro ⟨h,t⟩
    have a (x) : trial f d q x=n := t (fun _ => x)
    have m := (iffConstant f d q).mpr fun x => (a x).trans (a 0).symm
    simp [answer,h,m,a]

theorem witnesses (f d k q) :
    answer f d k q=.different ↔ One f d k q ∧
      ∃ x, counter f d q=some x ∧ 0<x ∧ x≤(ramp f d q).start+1 ∧
        trial f d q x≠trial f d q 0 := by
  rw [←domain]
  cases e : counter f d q with
  | none => cases c : accepts f d k q <;> simp [answer,e,c]
  | some x =>
    have hz := changed (trial f d q) ((ramp f d q).start+1) x e
    cases c : accepts f d k q <;> simp [answer,e,c,hz]

theorem different (f d k q) :
    answer f d k q=.different ↔ One f d k q ∧ ¬ ∃ n, Determined f d q n := by
  constructor
  · intro h
    exact ⟨((witnesses ..).mp h).1,fun ⟨n,b⟩ => by
      have u := (price ..).mpr ⟨((witnesses ..).mp h).1,b⟩
      rw [h] at u
      contradiction⟩
  · rintro ⟨h,b⟩
    cases j : answer f d k q with
    | outside =>
      have a := (domain ..).mpr h
      unfold answer at j
      rw [if_pos a] at j
      cases z : counter f d q <;> rw [z] at j <;> contradiction
    | different => rfl
    | unique n => exact (b ⟨n,((price ..).mp j).2⟩).elim

end Dogma.Guarantee.Settlement.Tail
