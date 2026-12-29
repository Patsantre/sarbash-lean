import Dogma.LateTrials
set_option autoImplicit false
namespace Dogma.Redress.Delay

theorem atLoss (c p t) : covers c p t=true ↔
    p.lo<p.hi ∧ p.hi≤c.debt.units ∧ ∀ i, p.lo≤i → i<p.hi → lateDebt c i t=true := by
  simp [covers,Part.fits,List.all_eq_true,part,and_assoc]



theorem collapse (c p a t r l b) :
    special .autonomous c p a t r l=some b ↔ special .attached c p a t r l=some b := by
  rw [common,common]
  constructor
  · rintro ⟨d,k,x,y,time,loss,then_,_,damage⟩
    have h := (delay_iff ..).mp damage
    obtain ⟨lt,le,atStart⟩ := (atLoss ..).mp h.2.1
    have now := ((atLoss ..).mp then_).2.2
    obtain ⟨start,fin⟩ := (Bool.and_eq_true ..).mp time
    have due := ((debtor_iff ..).mp (now _ (Nat.le_refl _) lt)).2.1
    refine ⟨d,k,x,y,time,loss,then_,.inr ((refusal ..).mpr ?_),damage⟩
    exact ⟨start,lt,le,fun i a b => ((debtor_iff ..).mp (now i a b)).1,
      d,k,x,y,due,fin,atStart,loss⟩
  · rintro ⟨d,k,x,y,time,loss,then_,_,damage⟩
    exact ⟨d,k,x,y,time,loss,then_,.inl rfl,damage⟩

structure InterestCase where
  lost : LossOfInterest
  portion : Part
  letter : Option Release.Refusal



def optionAt (c : Calendar) (i : InterestCase) (t : Moment) :=
  let x := i.lost
  c.debt.debtor != c.debt.creditor && x.debt==c.debt && x.dueToDelay==Evidence.yes && x.occurred.through x.observed &&
    x.observed.through t && covers c i.portion x.occurred

theorem option_iff (c i t) : optionAt c i t=true ↔
    c.debt.debtor≠c.debt.creditor ∧ i.lost.debt=c.debt ∧ i.lost.dueToDelay=.yes ∧ i.lost.occurred.through i.lost.observed=true ∧
    i.lost.observed.through t=true ∧ i.portion.lo<i.portion.hi ∧ i.portion.hi≤c.debt.units ∧
    ∀ n, i.portion.lo≤n → n<i.portion.hi → lateDebt c n i.lost.occurred=true := by
  simp [optionAt,atLoss,and_assoc]

theorem stopped (c i t n) (a : i.portion.lo≤n) (b : n<i.portion.hi)
    (h : prevents c n i.lost.occurred=true) : optionAt c i t=false := by
  rw [←Bool.not_eq_true,option_iff]
  rintro ⟨_,_,_,_,_,_,_,lateAt⟩
  have e := lateAt n a b
  rw [(excludes _ _ _ h).1] at e
  contradiction

def used (c : Calendar) (i : InterestCase) (t : Moment) :=
  optionAt c i t && i.letter.any (reject .exclusion c i.portion i.lost.occurred t)

theorem used_iff (c i t) : used c i t=true ↔
    optionAt c i t=true ∧ ∃ r, i.letter=some r ∧ reject .exclusion c i.portion i.lost.occurred t r=true := by
  cases q : i.letter <;> simp [used,q,Option.any]

def canStill (c : Calendar) (i : InterestCase) (t : Moment) :=
  optionAt c i t && allLive c i.portion t && !used c i t

theorem canStill_iff (c i t) : canStill c i t=true ↔
    optionAt c i t=true ∧ (∀ n, i.portion.lo≤n → n<i.portion.hi → openAt c n t=true) ∧
    used c i t=false := by
  simp [canStill,allLive,Part.fits,List.all_eq_true,part,and_assoc,option_iff]
  intros
  simp_all

def compensation (v : Scope) (c : Calendar) (i : InterestCase) (a : Fault.File)
    (t : Moment) (l : Loss) :=
  if optionAt c i t && (v==.autonomous || used c i t) then independently c i.portion a t i.lost l else none

theorem combination (v c i a t l b) : compensation v c i a t l=some b ↔
    optionAt c i t=true ∧ a.breach.event.through i.lost.occurred=true ∧
    delayLoss c i.portion a t l=some b ∧
    (v=.autonomous ∨ ∃ r, i.letter=some r ∧
      reject .exclusion c i.portion i.lost.occurred t r=true) := by
  unfold compensation
  rw [Defects.if_result,separately]
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,used_iff]
  constructor
  · rintro ⟨⟨h,or⟩,_,time,_,_,_,out⟩
    exact ⟨h,((Bool.and_eq_true ..).mp time).1,out,or.imp_right And.right⟩
  · rintro ⟨h,fr,out,or⟩
    refine ⟨⟨h,or.imp_right (fun k => ⟨h,k⟩)⟩,?_⟩
    simp only [optionAt,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨_,eq⟩,why⟩,obs⟩,byT⟩,cov⟩ := h
    exact ⟨eq,(Bool.and_eq_true ..).mpr ⟨fr,obs⟩,byT,why,cov,out⟩

theorem dependent_iff (c i a t l b) :
    compensation .attached c i a t l=some b ↔
      used c i t=true ∧ compensation .autonomous c i a t l=some b := by
  rw [combination,combination,used_iff]
  simp [and_assoc,and_left_comm,and_comm]

namespace Trials
open Fault.Trials (day)
def fork (c : Calendar) (p : Part) (whenLost seen : Nat) (d : Option Nat) :=
  let i : InterestCase := ⟨⟨sale,day seen,day whenLost,.yes⟩,p,d.map (refusalAt 4)⟩
  let remedy (v : Scope) := (compensation v c i (fault 2 false) (day 8) (loss true)).map Bond.units
  (optionAt c i (day 8),used c i (day 8),remedy .attached,remedy .autonomous)

theorem beforeLetter :
    let c := history 2 5 8
    let partialStop := {base with stops:=[(side 0,day 4)]}
    fork c all 2 7 (some 7)=(true,true,some 40,some 40) ∧
    fork c all 7 7 (some 7)=(false,false,none,none) ∧
    fork c all 2 7 none=(true,false,none,some 40) ∧
    fork base all 3 7 (some 2)=(true,false,none,some 40) ∧
    fork c all 2 9 (some 7)=(false,false,none,none) ∧
    fork partialStop all 2 7 (some 7)=(true,false,none,some 40) ∧
    fork partialStop (side 1) 2 7 (some 7)=(true,true,some 40,some 40) ∧
    fork accepted all 6 7 (some 7)=(false,false,none,none) ∧
    (delayLoss c all (fault 2 false) (day 8) (loss true)).map Bond.units=some 40 := by
  intro c partialStop
  repeat' first | apply And.intro | rfl
theorem consumed :
    let i : InterestCase := ⟨⟨sale,day 2,day 2,.yes⟩,all,none⟩
    canStill accepted i (day 3)=true ∧ canStill accepted i (day 4)=false ∧
    canStill base {i with letter:=some (refusalAt 4 4)} (day 4)=false ∧
    canStill base i (day 4)=true := by
  intro i; repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Delay
