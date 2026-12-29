import Dogma.DamagesTests
set_option autoImplicit false
namespace Dogma.Injury.Selection
open Obligations.Damages.PenaltyRecovery (Remedy)
open Obligations.Penalty (DamagesRule)
open Forfeit.Court.Total (Pair)
open Redress

theorem alternativeLoss (reading v t s history x src e a ps n) :
    (.chooseLoss,n) ∈ petition reading v t s history x src e a ps ↔
    (DamagesRule.chooseLoss,n) ∈ legalChoice reading v t s history x src e a ps ∧
    (read t a x.time ps).1=0 := petition_iff ..

theorem alternativePenalty (reading v t s history x src e a ps n) :
    (.choosePenalty,n) ∈ petition reading v t s history x src e a ps ↔
    (DamagesRule.choosePenalty,n) ∈ legalChoice reading v t s history x src e a ps ∧
    (read t a x.time ps).2=0 := petition_iff ..

theorem exclusivePenalty (reading v t s history x src e a ps n) :
    (.exclusive,n) ∈ petition reading v t s history x src e a ps ↔
    (DamagesRule.exclusive,n) ∈ legalChoice reading v t s history x src e a ps ∧
    (read t a x.time ps).2=0 := petition_iff ..



def approved (reading : Coverage) (x : Item Action) (a : Pair) (funds : Nat × Nat) (n : Nat)
    (row : DamagesRule × Nat × Nat) :=
  permits row.1 x.what.remedy && incompatibleCash row.1 funds==0 &&
    sought reading x.what.remedy row.1 a.loss.units funds.1 funds.2 row.2==n

def certain (reading v t s history x src e a ps n) :=
  let variants := settle v .after t x.time s (history++[x]) src e none a ps
  filed t s x && !variants.isEmpty &&
    variants.all (approved reading x a (read t a x.time ps) n)

theorem certain_iff (reading v t s history x src e a ps n) :
    certain reading v t s history x src e a ps n=true ↔
      let variants := settle v .after t x.time s (history++[x]) src e none a ps
      filed t s x=true ∧ variants≠[] ∧
      ∀ y ∈ variants, permits y.1 x.what.remedy=true ∧
        incompatibleCash y.1 (read t a x.time ps)=0 ∧
        sought reading x.what.remedy y.1 a.loss.units (read t a x.time ps).1
          (read t a x.time ps).2 y.2=n := by
  have empty {α : Type} (xs : List α) : xs.isEmpty=false ↔ xs≠[] := by
    cases xs <;> simp [List.isEmpty]
  simp [certain,approved,empty,List.all_eq_true,and_assoc]

theorem possibleAmount (reading v t s history x src e a ps n)
    (h : certain reading v t s history x src e a ps n=true) :
    ∃ r, (r,n) ∈ petition reading v t s history x src e a ps := by
  obtain ⟨p,ne,all⟩ := (certain_iff ..).mp h
  cases q : settle v .after t x.time s (history++[x]) src e none a ps with
  | nil => exact (ne q).elim
  | cons y ys =>
    have m : y ∈ settle v .after t x.time s (history++[x]) src e none a ps := by rw [q];simp
    obtain ⟨a,b,c⟩ := all y m
    exact ⟨y.1,(petition_iff ..).mpr ⟨(legalChoice_iff ..).mpr ⟨p,a,y.2,m,c⟩,b⟩⟩

theorem uniqueAmount (reading v t s history x src e a ps n r m)
    (h : certain reading v t s history x src e a ps n=true)
    (q : (r,m) ∈ petition reading v t s history x src e a ps) : m=n := by
  obtain ⟨_,_,z,f,k⟩ := (legalChoice_iff ..).mp ((petition_iff ..).mp q).1
  exact k.symm.trans (((certain_iff ..).mp h).2.2 (r,z) f).2.2

namespace Trials
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair payIn)

def sure (r : Remedy) (ps : List (Item Delivery)) (x : Option Source) (n : Nat) :=
  certain .received .request t (day 6) [] (filing 9 .filed r) x (proveLoss 40) pair ps n
def both := some {stated with applies:=.unknown}
def feeOnly := some (term .exclusive)

theorem stillOpen :
    only .received .penalty [] feeOnly=[(.exclusive,15)] ∧
    only .received .penalty [payIn 8 9 3 1] feeOnly=[] ∧
    only .received .penalty [payIn 8 9 3 40] feeOnly=[] ∧
    only .received .penalty [payIn 8 18 3 40] feeOnly=[(.exclusive,15)] ∧
    only .received .penalty [payIn 8 9 6 40] feeOnly=[(.exclusive,15)] ∧
    only .received .damages [payIn 8 8 3 1] both=[(.offset,39)] ∧
    sure .damages [payIn 8 8 3 1] both 39=false ∧
    sure .damages [payIn 8 8 3 1] none 39=true ∧
    sure .damages [] both 40=true ∧
    sure .penalty [payIn 8 9 3 1] feeOnly 15=false ∧
    sure .penalty [] feeOnly 15=true ∧ sure .penalty [] feeOnly 14=false ∧
    sure .damages [] (some {stated with applies:=.conflict}) 40=false := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Injury.Selection
