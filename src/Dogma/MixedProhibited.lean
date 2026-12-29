import Dogma.MixedCertain
import Dogma.Negative
set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Basis
open Injury.Restraint

theorem kind (r v x q l c t ys z) (h : settle r v x q l c t ys=some z) :
    (violation x.file.breach).suitable=true ∧
    (x.file.breach.debt.conduct=.abstain → x.file.breach.kind=.forbidden) ∧
    (x.file.breach.kind=.forbidden → x.file.breach.debt.conduct=.abstain) := by
  obtain ⟨⟨e,k⟩,_⟩ := (account ..).mp h
  have y := k.1.2.2.2.2.1
  refine ⟨(Injury.Selection.suitable_iff ..).mpr y,?_⟩
  rcases y with ⟨a,b|b⟩|⟨a,b⟩ <;> simp [a,b]



def order (w : Rule) (a : Terms) (b : Lot) (r v) (x : Hearing) (q l c t ys) :=
  if x.assessment.lot==some (w,a,b) &&
      Injury.Restraint.verdict w a b x.assessment.date x.assessment.date==.yes && x.file.breach==Injury.Restraint.incident a b
  then settle r v x q l c t ys else none

theorem assessed (w a b r v x q l c t ys z) :
    order w a b r v x q l c t ys=some z ↔
      x.assessment.lot=some (w,a,b) ∧
      Injury.Restraint.verdict w a b x.assessment.date x.assessment.date=.yes ∧ x.file.breach=Injury.Restraint.incident a b ∧
      (∃ e,Witness x e) ∧ ∀ e,Witness x e → (e,q,z)∈pay r v x l c t ys := by
  rw [←account]
  unfold order
  split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq] at h
  · simp [h.1.1,h.1.2,h.2]
  · exact ⟨(fun u => by cases u),fun u => (h ⟨⟨u.1,u.2.1⟩,u.2.2.1⟩).elim⟩

theorem sameSale (w a b r v x q l c t ys z w' a' b' r' v' x' q' l' c' t' ys' z')
    (p : order w a b r v x q l c t ys=some z)
    (s : order w' a' b' r' v' x' q' l' c' t' ys'=some z')
    (e : x.assessment=x'.assessment) :
    w=w' ∧ a=a' ∧ b=b' ∧ x.loss=x'.loss ∧ x.file.breach=x'.file.breach := by
  obtain ⟨k,_,g,⟨_,a₁⟩,_⟩ := (assessed ..).mp p
  obtain ⟨j,_,h,⟨_,a₂⟩,_⟩ := (assessed ..).mp s
  rw [e,j] at k
  simp only [Option.some.injEq,Prod.mk.injEq] at k
  obtain ⟨rfl,rfl,rfl⟩ := k
  exact ⟨rfl,rfl,rfl,a₁.1.2.1.symm.trans (by rw [e];exact a₂.1.2.1),g.trans h.symm⟩
end Dogma.Redress.Shared.Division.Basis
