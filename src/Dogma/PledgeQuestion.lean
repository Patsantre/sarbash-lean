import Dogma.PledgeTrials





set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Question

structure Ratio where
  oldNumerator : Nat
  newNumerator : Nat
  denominator : Nat
  unused : Nat
  deriving Repr, DecidableEq

structure Comparison where
  originalFirst : Sale
  equalRank : Ratio
  deriving Repr, DecidableEq

def ratio (n : Nat) (a : Interest) :=
  let d := a.old + a.fresh
  let fund := min n d
  Ratio.mk (a.old*fund) (a.fresh*fund) d (n-fund)

def Shares (n : Nat) (a : Interest) (x : Ratio) :=
  x.denominator = a.old+a.fresh ∧
  x.oldNumerator = a.old * min n x.denominator ∧
  x.newNumerator = a.fresh * min n x.denominator ∧
  min n x.denominator + x.unused = n

theorem split_iff (n a q) : ratio n a=q ↔ Shares n a q := by
  cases q
  simp only [ratio,Ratio.mk.injEq,Shares]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,by omega⟩
  · rintro ⟨rfl,rfl,rfl,t⟩
    exact ⟨rfl,rfl,rfl,by omega⟩

theorem whole (n a q) (h : Shares n a q) :
    q.oldNumerator+q.newNumerator+q.denominator*q.unused=q.denominator*n ∧
    q.oldNumerator≤q.denominator*a.old ∧ q.newNumerator≤q.denominator*a.fresh ∧
    q.oldNumerator * a.fresh=q.newNumerator * a.old := by
  obtain ⟨d,u,v,t⟩ := h
  rw [u,v]
  refine ⟨?_,?_,?_,?_⟩
  · rw [←Nat.add_mul,←d,←Nat.mul_add,t]
  · rw [Nat.mul_comm q.denominator];exact Nat.mul_le_mul_left _ (Nat.min_le_right ..)
  · rw [Nat.mul_comm q.denominator];exact Nat.mul_le_mul_left _ (Nat.min_le_right ..)
  · simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

def together (b : Case) (g : Scope) :=
  b.payment.secured == b.payment.primary.b &&
  g.lien.provider != b.payment.primary.b.debtor && decide (0<g.maximum)

def compare (b : Case) (g : Scope) (n : Nat) :=
  if together b g then
    ((quotes b g .allClaims n).filter
      (fun x => decide (x.interest.old+x.interest.fresh=b.payment.primary.b.units))).map
        (fun x => Comparison.mk x (ratio n x.interest))
  else []

def Agreed (b : Case) (g : Scope) (n : Nat) (x : Comparison) :=
  b.payment.secured = b.payment.primary.b ∧
  g.lien.provider ≠ b.payment.primary.b.debtor ∧ 0<g.maximum ∧
  (∃ z, titleOf b=some z ∧ clause b .security=some true ∧ other b g=true ∧
    Covered z g x.originalFirst.interest ∧ Feasible .allClaims z n x.originalFirst) ∧
  x.originalFirst.interest.old+x.originalFirst.interest.fresh=b.payment.primary.b.units ∧
  Shares n x.originalFirst.interest x.equalRank

theorem compare_iff (b g n x) : x ∈ compare b g n ↔ Agreed b g n x := by
  cases x with
  | mk p q =>
    unfold compare
    split
    · next ok =>
      simp [together] at ok
      simp only [List.mem_map,List.mem_filter,decide_eq_true_eq,Comparison.mk.injEq,Agreed,←quoted]
      constructor
      · rintro ⟨r,⟨a,d⟩,rfl,t⟩
        exact ⟨ok.1.1,ok.1.2,ok.2,a,d,(split_iff ..).mp t⟩
      · rintro ⟨_,_,_,a,d,t⟩
        exact ⟨_,⟨a,d⟩,rfl,(split_iff ..).mpr t⟩
    · next fail =>
      simp only [List.not_mem_nil,false_iff]
      exact fun h => fail (by simp [together,h.1,h.2.1,h.2.2.1])

theorem intact (b g n x) (ok : x ∈ compare b g n) :
    let r := x.originalFirst
    let q := x.equalRank
    r.toOld+r.toNew+r.unused=n ∧ (0<r.toNew → r.toOld=r.interest.old) ∧
    q.denominator=g.maximum ∧ 0<q.denominator ∧
    q.oldNumerator+q.newNumerator+q.denominator*q.unused=q.denominator*n ∧
    q.oldNumerator≤q.denominator*r.interest.old ∧
    q.newNumerator≤q.denominator*r.interest.fresh ∧
    q.oldNumerator*r.interest.fresh=q.newNumerator*r.interest.old := by
  obtain ⟨_,_,pos,⟨z,_,_,_,cover,how⟩,_,s⟩ := (compare_iff ..).mp ok
  have d := s.1.trans cover.2.2.2.2.1
  exact ⟨(noSecond _ _ _ _ how).1,(noSecond _ _ _ _ how).2.1,d,d.symm ▸ pos,whole _ _ _ s⟩

end Dogma.Personal.Transfer.Collateral.Question
