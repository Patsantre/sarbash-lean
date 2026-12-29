import Dogma.PledgeQuestion

set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Question

def public (b : Case) (g : Scope) (n : Nat) :=
  if (titleOf b).any (fun z => g.maximum == z.held+z.successor.units)
  then compare b g n else []

theorem public_iff (b g n x) : x ∈ public b g n ↔
    Agreed b g n x ∧ ∃ z, titleOf b=some z ∧
      x.originalFirst.interest.old=z.held ∧ x.originalFirst.interest.fresh=z.successor.units := by
  have guard : (titleOf b).any (fun z => g.maximum == z.held+z.successor.units)=true ↔
      ∃ z, titleOf b=some z ∧ g.maximum=z.held+z.successor.units := by
    cases titleOf b <;> simp [Option.any]
  unfold public
  constructor
  · intro ok
    split at ok
    · next g0 =>
      have a := (compare_iff ..).mp ok
      obtain ⟨z,t,sum⟩ := guard.mp g0
      obtain ⟨y,k,_,_,cov,_⟩ := a.2.2.2.1
      cases Option.some.inj (k.symm.trans t)
      have d := fullCover _ _ _ ((extent_iff ..).mpr cov) sum
      exact ⟨a,_,k,d.1,d.2.1⟩
    · contradiction
  · rintro ⟨h,z,t,a,d⟩
    have keep := h
    obtain ⟨_,_,_,⟨_,_,_,_,cov,_⟩,_⟩ := keep
    have ok := guard.mpr ⟨z,t,by rw [←a,←d];exact cov.2.2.2.2.1.symm⟩
    rw [if_pos ok]
    exact (compare_iff ..).mpr h

def Equal (r : Comparison) :=
  r.originalFirst.toOld * r.equalRank.denominator = r.equalRank.oldNumerator ∧
  r.originalFirst.toNew * r.equalRank.denominator = r.equalRank.newNumerator

theorem distinct (b g n x) (ok : x ∈ public b g n)
    (a : 0 < x.originalFirst.interest.old)
    (d : 0 < x.originalFirst.interest.fresh) :
    Equal x ↔ n=0 ∨ g.maximum≤n := by
  obtain ⟨h,z,t,e,f⟩ := (public_iff ..).mp ok
  obtain ⟨_,_,_,⟨y,k,_,_,cov,feas⟩,_,share⟩ := h
  cases Option.some.inj (k.symm.trans t)
  have eq := (distribution ..).mpr feas
  have old : x.originalFirst.toOld = min n x.originalFirst.interest.old :=
    (congrArg Sale.toOld eq).symm
  have mx := cov.2.2.2.2.1
  have num := share.1
  constructor
  · intro both
    have j := both.1.trans share.2.1
    rw [old,num] at j
    by_cases cut : n≤x.originalFirst.interest.old
    · rw [Nat.min_eq_left cut,Nat.min_eq_left (by omega),Nat.mul_add,
        Nat.mul_comm x.originalFirst.interest.old] at j
      left
      have u : n*x.originalFirst.interest.fresh=0 := by omega
      exact Nat.eq_of_mul_eq_mul_right d (by rw [u,Nat.zero_mul])
    · rw [Nat.min_eq_right (by omega)] at j
      have q := Nat.eq_of_mul_eq_mul_left a j
      omega
  · rintro (rfl|enough)
    · have i := feas.2.2.1
      have m : x.originalFirst.toOld=0 := by omega
      have l : x.originalFirst.toNew=0 := by omega
      simp [Equal,m,l,share.2.1,share.2.2.1]
    · have u : x.originalFirst.toOld=x.originalFirst.interest.old := by omega
      have i : x.originalFirst.toNew=x.originalFirst.interest.fresh := by
        have j := congrArg Sale.toNew eq
        have gt : ¬ min n x.originalFirst.interest.old < z.held := by
          rw [←old,u,e];omega
        simp only [distribute,gt,and_false,if_false] at j
        omega
      simp only [Equal,u,i,share.2.1,share.2.2.1,num,mx,Nat.min_eq_right enough,and_self]

end Dogma.Personal.Transfer.Collateral.Question
