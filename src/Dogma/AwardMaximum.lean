import Dogma.AwardCases
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Injury.Selection.Awards
open Obligations.Damages.PenaltyRecovery (Remedy)
open Obligations.Penalty (DamagesRule)
open Forfeit.Court.Total (Pair)

def spare (v : Coverage) (a : Pair) (b : Book) (x : Item Action) (r : DamagesRule) :=
  available v r x.what.remedy a.charge.units a.loss.units (charged b .penalty) (charged b .damages)

def infimum (f : DamagesRule → Nat) : List DamagesRule → Nat
  | [] => 0
  | [r] => f r
  | r::k::ks => min (f r) (infimum f (k::ks))

theorem allRules (f rs n) (h : rs≠[]) :
    n≤infimum f rs ↔ ∀ r∈rs, n≤f r := by
  induction rs with
  | nil => contradiction
  | cons r xs ih =>
    cases xs
    · simp [infimum]
    · simp only [infimum,List.forall_mem_cons,Nat.le_min,ih (by simp)]



def maximum (v lock t s b x src e a) :=
  if resolve v lock t s b x src e a 0 then
    some (infimum (spare v a b x) (plans lock t s b x src))
  else none

theorem smaller (v r a b k n) :
    strict v r a b k n=true ↔ strict v r a b k 0=true ∧
      n≤available v r k a.charge.units a.loss.units (charged b .penalty) (charged b .damages) := by
  simp [strict,and_assoc]

theorem complete (v lock t s b x src e a n) :
    resolve v lock t s b x src e a n=true ↔
      ∃ m, maximum v lock t s b x src e a=some m ∧ n≤m := by
  constructor
  · intro h
    obtain ⟨ready,ne,every⟩ := (resolves ..).mp h
    have ok : resolve v lock t s b x src e a 0=true :=
      (resolves ..).mpr ⟨ready,ne,fun r u => ⟨(every r u).1,((smaller ..).mp (every r u).2).1⟩⟩
    refine ⟨_,by rw [maximum,if_pos ok],(allRules _ _ _ ne).mpr ?_⟩
    exact fun r u => ((smaller ..).mp (every r u).2).2
  rintro ⟨m,h,k⟩
  unfold maximum at h
  split at h
  · next ok =>
    cases h
    obtain ⟨ready,ne,every⟩ := (resolves ..).mp ok
    exact (resolves ..).mpr ⟨ready,ne,fun r u =>
      ⟨(every r u).1,(smaller ..).mpr ⟨(every r u).2,(allRules _ _ _ ne).mp k r u⟩⟩⟩
  · contradiction

namespace Examples
open Trials
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair)
def ceilingAt (b : Book) (k : Remedy) (src := (none : Option Source)) :=
  maximum .received .request t (day 6) b (filing 9 .filed k) src (proveLoss 40) pair

theorem maxima :
    ceilingAt (damages 40) .penalty=some 0 ∧
    ceilingAt (damages 39) .penalty=some 1 ∧
    ceilingAt (damages 40) .penalty (some stated)=none ∧
    ceilingAt (damages 40) .penalty (some (term .cumulative))=some 15 ∧
    ceilingAt (damages 40) .penalty (some {term .cumulative with applies:=.unknown})=some 0 ∧
    ceilingAt (fee 15) .damages=some 25 ∧
    ceilingAt part .damages=some 30 ∧ ceilingAt another .damages=some 24 ∧
    ceilingAt (part++[pay 5 5 (some 3)]) .damages=none := by
  repeat' first | apply And.intro | rfl
end Examples
end Dogma.Injury.Selection.Awards
