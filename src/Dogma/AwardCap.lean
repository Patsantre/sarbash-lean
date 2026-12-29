import Dogma.AwardChoices
import Dogma.LimitEpisode



set_option autoImplicit false
namespace Dogma.Injury.Selection.Awards.Cap
open Obligations.Penalty (DamagesRule)
open Obligations.Damages.PenaltyRecovery (Remedy)
open Redress.Cap (Law)
open Forfeit.Court.Total (Pair)

def allowance (w r p e l) :=
  (base w r p (capOnly e l).1 (capOnly e l).2).damages

def counted (b : Book) (k : Remedy) (n : Nat) :=
  charged b .damages + if k=.damages then n else 0

def boundedClaims (w lock t s b x src e l a n) :=
  (Ways.possible .accrued lock t s b x src e a n).filter fun r =>
    decide (counted b x.what.remedy n ≤ allowance w r a.charge.units e l)

theorem ledger (w lock t s b x src e l a n r) :
    r ∈ boundedClaims w lock t s b x src e l a n ↔
    r ∈ Ways.possible .accrued lock t s b x src e a n ∧
    amount b (paid .damages) + unpaid b .damages + (if x.what.remedy=.damages then n else 0)
       ≤ allowance w r a.charge.units e l := by
  simp only [boundedClaims,List.mem_filter,decide_eq_true_eq,counted]
  apply and_congr_right
  intro q
  have h := ((Ways.history ..).mp q).1
  simp only [ready,Bool.and_eq_true] at h
  rw [accounted _ _ ((sound_iff ..).mp h.1.1.1).2.2.2.2.2]

theorem guarded (w lock t s b x src e l a n r h)
    (ok : r ∈ boundedClaims w lock t s b x src e l a n)
    (lim : (capOnly e l).2=some h) :
    amount b (paid .damages) + unpaid b .damages + (if x.what.remedy=.damages then n else 0) ≤ h := by
  apply Nat.le_trans ((ledger ..).mp ok).2
  unfold allowance
  rw [lim]
  exact limit ..

theorem formula (p e l h) (m : (capOnly e l).2=some h) :
    let d := (capOnly e l).1
    allowance .after .offset p e l=min (d-p) h ∧
    allowance .before .offset p e l=min d h-p ∧
    (∀ w, allowance w .cumulative p e l=min d h ∧
      allowance w .chooseLoss p e l=min d h ∧ allowance w .exclusive p e l=0 ∧
      allowance w .choosePenalty p e l=0) := by
  simp only [allowance,m]
  refine ⟨(times ..).1,(times ..).2.1,?_⟩
  intro w
  cases w <;> simp [base,before,ceiling,Option.elim,DamagesRule.split] <;> omega

theorem unaffected (w lock t s b x src e a n r) :
    r ∈ boundedClaims w lock t s b x src e none a n ↔
    r ∈ Ways.possible .accrued lock t s b x src e a n := by
  simp only [boundedClaims,List.mem_filter,decide_eq_true_eq]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨h1,_,_,_,_,_,z⟩ := (Ways.history ..).mp h
  have ok := (extended _ _ _ _ _ _ z).2
  have eq : a.loss.units=Redress.Cap.full e := by
    simp only [ready,joins,Bool.and_eq_true,and_assoc,beq_iff_eq] at h1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := h1
    exact g
  have cap0 : capOnly e none=(Redress.Cap.full e,none) := rfl
  have harm := ((decide_eq_true_eq ..).mp ok).2.1
  unfold allowance counted
  rw [cap0,←eq]
  cases r <;> cases w <;> exact harm
end Dogma.Injury.Selection.Awards.Cap
