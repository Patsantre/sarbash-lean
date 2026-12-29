import Dogma.AmountQualityTests
set_option autoImplicit false
namespace Dogma.AmountQuality
open Redress Redress.Release Redress.Release.Later Redress.Release.Later.Extra
open Redress.Release.Later.Extra.Quantity
open Redress.Release.Later.Extra.Quantity.Separate (Version)
open CommonReading




theorem nil_iff {x w v a} (h : (v,a) ∈ run x w) :
    a.current.units=some 0 ↔
      (Authorized (policy x v) x.f v.scope ∧ Full x.s x.f ((policy x v).payUntil.time x.f x.t)) ∨
      (v.receipt=true ∧ (w=.acceptance ∨ w=.qualitySurvives ∧ x.f.faulty=false)) := by
  have ht := (run_iff ..).mp h
  have pos := ht.1.1.1.2.1
  have big := ht.1.1.1.2.2.1
  have now := ht.2.2.2.2.2
  have f := now.1.2.2.2.2
  rw [now.2.2,←f.2.2,←f.1]
  have zero : outstanding x.f (policy x v) a.current.tender=0 := by
    simp [outstanding,Nat.sub_eq_zero_of_le (Nat.le_of_lt big)]
  cases pay : a.current.tender.paymentReleases <;>
    cases kind : a.current.tender.act.original <;>
    simp [openUnits,JointAnswer.Pair.obligation,pay,kind,zero,Nat.ne_of_gt pos]

theorem oneHistory {x w v a n} (h : (v,a) ∈ run x w) (pos : 0<n)
    (left : a.current.units=some n) :
    a.current.tender.paymentReleases=false ∧
    ¬(v.receipt=true ∧ (w=.acceptance ∨ w=.qualitySurvives ∧ x.f.faulty=false)) := by
  have g := mt (nil_iff h).mpr (by rw [left]; simp [Nat.ne_of_gt pos])
  have p := ((run_iff ..).mp h).2.2.2.2.2.1.2.2.2.2.2.2
  exact ⟨Bool.eq_false_iff.mpr (fun u => g (Or.inl (p.mp u))),fun u => g (Or.inr u)⟩
end Dogma.AmountQuality
